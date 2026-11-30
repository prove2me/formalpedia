-- Prove2me | solution 1 for Montgomery.move_at_vertex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:57:51.581017+00:00
-- url     : https://prove2.me/submissions/cd925c22-11b0-4041-aaae-2e8e7a14ccc6

module
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets
public import Definitions.hex_06.hex_55.Def_Montgomery_Split
public import Definitions.hex_7d.hex_2a.Def_Montgomery_Move
public import Theorems.hex_88.hex_d7.Thm_Montgomery_load_list_sum
public import Theorems.hex_57.hex_59.Thm_Montgomery_total_list_sum
public import Theorems.hex_b3.hex_bc.Thm_Montgomery_list_sum_apply
public import Theorems.hex_62.hex_cc.Thm_Montgomery_abs_list_sum_le
public import Theorems.hex_80.hex_02.Thm_Montgomery_list_sum_finset_sum
public import Theorems.hex_9a.hex_25.Thm_Montgomery_list_sum_eq_zero
public import Theorems.hex_c5.hex_0d.Thm_Montgomery_termA_eq
public import Theorems.hex_08.hex_87.Thm_Montgomery_termB_eq
public import Theorems.hex_9b.hex_81.Thm_Montgomery_card_inter_pair_le_one
public import Theorems.hex_1e.hex_a7.Thm_Montgomery_Dense_mono
public import Theorems.hex_14.hex_12.Thm_Montgomery_Dense_pos
public import Theorems.hex_08.hex_6f.Thm_Montgomery_SignOK_mono
public import Theorems.hex_6b.hex_65.Thm_Montgomery_exists_split
public import Theorems.hex_56.hex_18.Thm_Montgomery_gadget_one
public import Theorems.hex_c7.hex_31.Thm_Montgomery_gadget_two
public import Theorems.hex_8e.hex_b9.Thm_Montgomery_ind_neg
public import Theorems.hex_5c.hex_45.Thm_Montgomery_ind_nonneg
public import Theorems.hex_05.hex_5b.Thm_Montgomery_ind_pos
public import Theorems.hex_d1.hex_c9.Thm_Montgomery_injOn_part_of_isClique
public import Theorems.hex_1b.hex_a6.Thm_Montgomery_load_add
public import Theorems.hex_f8.hex_ad.Thm_Montgomery_load_smul
public import Theorems.hex_4b.hex_32.Thm_Montgomery_load_sum
public import Theorems.hex_be.hex_fe.Thm_Montgomery_mem_nbrIn_iff
public import Theorems.hex_f7.hex_4f.Thm_Montgomery_total_add
public import Theorems.hex_b0.hex_94.Thm_Montgomery_total_smul
public import Theorems.hex_62.hex_fa.Thm_Montgomery_total_sum


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
set_option maxHeartbeats 1000000
namespace Montgomery
theorem _root_.solution {n : ℕ} (hD : Dense G part n (1 / (8 * (r : ℝ) ^ 2))) (hr : 3 ≤ r)
    (hn : 8 * r ^ 2 ≤ n) {j : Fin r} {v : V} (hv : part v = j) (s : ℝ) (z : V → ℝ)
    (hz : ∀ i, i ≠ j → ∑ u ∈ nbrIn G part v i, z u = s) {W : Finset V}
    (hW : NeighbourRich G part j W) (hWne : W.Nonempty) (hvW : v ∉ W) :
    ∃ ψ : Finset V → ℝ, total r G ψ = 0 ∧
      -- A1
      (∀ u, G.Adj v u → load r G ψ v u = z u) ∧
      -- A2
      (∀ p q, G.Adj p q → (p ∉ W ∧ p ≠ v ∧ q ∉ W ∧ q ≠ v) ∨ (¬ G.Adj v p ∧ ¬ G.Adj v q) →
        load r G ψ p q = 0) ∧
      -- A3
      (∀ u w, G.Adj u w → u ∈ W → G.Adj v w → |load r G ψ u w| ≤ 2 * |z w| / #W) ∧
      -- A4
      ∀ K ∈ G.cliqueFinset r, |ψ K| ≤ moveBound G part n v z W K := by
  classical
  have hG := hD.partite
  have hn0 : 0 < n := hD.pos v
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hδ16 : Dense G part n (1 / (16 * (r : ℝ))) := hD.mono (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith)
  have hk0 : (0 : ℝ) ≤ k G part univ := Nat.cast_nonneg _
  have hWpos : (0 : ℝ) < #W := by exact_mod_cast card_pos.2 hWne
  have hWj : ∀ y ∈ W, part y = j := hW.1
  -- vertices adjacent to `v` lie outside part `j`
  have hadjpart : ∀ u, G.Adj v u → part u ≠ j := fun u hu h => hG v u hu (hv.trans h.symm)
  have hWnadj : ∀ y ∈ W, ¬ G.Adj v y := fun y hy h => hadjpart y h (hWj y hy)
  -- Lemma 4.4
  obtain ⟨𝒜, ℬ, hOK, hS, hid⟩ := exists_split hG hv s z hz
  -- the gadgets, as functions of their parameters
  have H1 : ∀ (v' : V) (w : Fin r → V), ∃ φ : Finset V → ℝ, v' ∈ W →
      (∀ i, i ≠ j → part (w i) = i ∧ G.Adj v (w i) ∧ G.Adj v' (w i)) →
      total r G φ = 0 ∧
        (∀ p q, p ≠ q → load r G φ p q = target₁ ((univ.erase j).image w) v v' p q) ∧
        ∀ K ∈ G.cliqueFinset r,
          |φ K| ≤ if #(K ∩ (univ.erase j).image w) = 1 ∧ #(K ∩ {v, v'}) = 1 then
              (2 : ℝ) * n ^ 2 / k G part univ
            else if #(K ∩ (univ.erase j).image w) = 0 ∧ #(K ∩ {v, v'}) = 1 then
              2 * r * n / k G part univ
            else 0 := by
    intro v' w
    by_cases h : v' ∈ W ∧ ∀ i, i ≠ j → part (w i) = i ∧ G.Adj v (w i) ∧ G.Adj v' (w i)
    · obtain ⟨φ, h1⟩ := gadget_one hD hr hn hv (hWj v' h.1) (fun e => hvW (e ▸ h.1)) w h.2
      exact ⟨φ, fun _ _ => h1⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Φ1 hΦ1 using H1
  have H2 : ∀ (v' u₁ u₂ : V), ∃ φ : Finset V → ℝ, v' ∈ W → G.Adj v u₁ → G.Adj v u₂ →
      G.Adj v' u₁ → G.Adj v' u₂ → part u₁ = part u₂ → u₁ ≠ u₂ →
      total r G φ = 0 ∧ (∀ p q, load r G φ p q = target₂ v v' u₁ u₂ p q) ∧
        ∀ K ∈ G.cliqueFinset r,
          |φ K| ≤ if #(K ∩ {v, v', u₁, u₂}) = 2 then (2 : ℝ) * n ^ 2 / k G part univ else 0 := by
    intro v' u₁ u₂
    by_cases h : v' ∈ W ∧ G.Adj v u₁ ∧ G.Adj v u₂ ∧ G.Adj v' u₁ ∧ G.Adj v' u₂ ∧
        part u₁ = part u₂ ∧ u₁ ≠ u₂
    · obtain ⟨hv'W, a1, a2, a3, a4, hpu, hne⟩ := h
      obtain ⟨φ, h1⟩ := gadget_two hδ16 (i := j) (j := part u₁) (Ne.symm (hadjpart u₁ a1)) hv
        (hWj v' hv'W) rfl hpu.symm (fun e => hvW (e ▸ hv'W)) hne a1 a2 a3 a4
      exact ⟨φ, fun _ _ _ _ _ _ _ => h1⟩
    · exact ⟨0, fun a b c d e f g => absurd ⟨a, b, c, d, e, f, g⟩ h⟩
  choose Φ2 hΦ2 using H2
  -- the sets of common neighbours in `W`
  let UA : (Fin r → V) → Finset V := fun w => (univ.erase j).image w
  let WA : (Fin r → V) → Finset V := fun w => {y ∈ W | ∀ x ∈ UA w, G.Adj x y}
  let WB : V → V → Finset V := fun u₁ u₂ => {y ∈ W | ∀ x ∈ ({u₁, u₂} : Finset V), G.Adj x y}
  have hUA_adj : ∀ p ∈ 𝒜, ∀ x ∈ UA p.1, G.Adj v x := by
    intro p hp x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    exact (mem_nbrIn_iff.1 (hOK.1 p hp i (mem_erase.1 hi).1)).1
  have hUA_card : ∀ p ∈ 𝒜, #(UA p.1) = r - 1 := by
    intro p hp
    rw [card_image_of_injOn, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
    intro i hi i' hi' h
    have h1 := (mem_nbrIn_iff.1 (hOK.1 p hp i (mem_erase.1 hi).1)).2
    have h2 := (mem_nbrIn_iff.1 (hOK.1 p hp i' (mem_erase.1 hi').1)).2
    rw [← h1, ← h2]
    exact congrArg part h
  have hB_adj : ∀ p ∈ ℬ, G.Adj v p.1 ∧ G.Adj v p.2.1 ∧ part p.1 = part p.2.1 ∧ p.1 ≠ p.2.1 := by
    intro p hp
    obtain ⟨i, _, h1, h2⟩ := hOK.2 p hp
    obtain ⟨_, hz1, hz2⟩ := hS.2 p hp
    refine ⟨(mem_nbrIn_iff.1 h1).1, (mem_nbrIn_iff.1 h2).1,
      (mem_nbrIn_iff.1 h1).2.trans (mem_nbrIn_iff.1 h2).2.symm, fun h => ?_⟩
    rw [h] at hz1
    linarith
  have hWA : ∀ p ∈ 𝒜, (#W : ℝ) ≤ 2 * #(WA p.1) := by
    intro p hp
    have := hW.2 (UA p.1) (fun x hx => hadjpart x (hUA_adj p hp x hx))
      (by rw [hUA_card p hp]; omega)
    exact_mod_cast this
  have hWB : ∀ p ∈ ℬ, (#W : ℝ) ≤ 2 * #(WB p.1 p.2.1) := by
    intro p hp
    obtain ⟨a1, a2, _, _⟩ := hB_adj p hp
    have := hW.2 {p.1, p.2.1} (by
        intro x hx
        rw [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        exacts [hadjpart _ a1, hadjpart _ a2])
      ((card_insert_le _ _).trans (by simp; omega))
    exact_mod_cast this
  have hWA_pos : ∀ p ∈ 𝒜, (0 : ℝ) < #(WA p.1) := fun p hp => by linarith [hWA p hp]
  have hWB_pos : ∀ p ∈ ℬ, (0 : ℝ) < #(WB p.1 p.2.1) := fun p hp => by linarith [hWB p hp]
  have hWA_inv : ∀ p ∈ 𝒜, 1 / (#(WA p.1) : ℝ) ≤ 2 / #W := fun p hp => by
    rw [div_le_div_iff₀ (hWA_pos p hp) hWpos]
    linarith [hWA p hp]
  have hWB_inv : ∀ p ∈ ℬ, 1 / (#(WB p.1 p.2.1) : ℝ) ≤ 2 / #W := fun p hp => by
    rw [div_le_div_iff₀ (hWB_pos p hp) hWpos]
    linarith [hWB p hp]
  -- the gadget hypotheses
  have hg1 : ∀ p ∈ 𝒜, ∀ v' ∈ WA p.1, total r G (Φ1 v' p.1) = 0 ∧
      (∀ a b, a ≠ b → load r G (Φ1 v' p.1) a b = target₁ (UA p.1) v v' a b) ∧
      ∀ K ∈ G.cliqueFinset r,
        |Φ1 v' p.1 K| ≤ if #(K ∩ UA p.1) = 1 ∧ #(K ∩ {v, v'}) = 1 then
            (2 : ℝ) * n ^ 2 / k G part univ
          else if #(K ∩ UA p.1) = 0 ∧ #(K ∩ {v, v'}) = 1 then 2 * r * n / k G part univ
          else 0 := by
    intro p hp v' hv'
    obtain ⟨hv'W, hv'adj⟩ := mem_filter.1 hv'
    refine hΦ1 v' p.1 hv'W fun i hi => ?_
    have h1 := mem_nbrIn_iff.1 (hOK.1 p hp i hi)
    exact ⟨h1.2, h1.1, (hv'adj (p.1 i) (mem_image_of_mem _ (mem_erase.2 ⟨hi, mem_univ i⟩))).symm⟩
  have hg2 : ∀ p ∈ ℬ, ∀ v' ∈ WB p.1 p.2.1, total r G (Φ2 v' p.1 p.2.1) = 0 ∧
      (∀ a b, load r G (Φ2 v' p.1 p.2.1) a b = target₂ v v' p.1 p.2.1 a b) ∧
      ∀ K ∈ G.cliqueFinset r, |Φ2 v' p.1 p.2.1 K| ≤
        if #(K ∩ {v, v', p.1, p.2.1}) = 2 then (2 : ℝ) * n ^ 2 / k G part univ else 0 := by
    intro p hp v' hv'
    obtain ⟨hv'W, hv'adj⟩ := mem_filter.1 hv'
    obtain ⟨a1, a2, hpp, hne⟩ := hB_adj p hp
    exact hΦ2 v' p.1 p.2.1 hv'W a1 a2 (hv'adj p.1 (by simp)).symm
      (hv'adj p.2.1 (by simp)).symm hpp hne
  -- facts on the special vertices
  have hvUA : ∀ p ∈ 𝒜, v ∉ UA p.1 := fun p hp h => G.irrefl (hUA_adj p hp v h)
  have hWUA : ∀ p ∈ 𝒜, ∀ y ∈ W, y ∉ UA p.1 := fun p hp y hy h => hWnadj y hy (hUA_adj p hp y h)
  have hWA_W : ∀ p ∈ 𝒜, WA p.1 ⊆ W := fun p _ => filter_subset _ _
  have hWB_W : ∀ p ∈ ℬ, WB p.1 p.2.1 ⊆ W := fun p _ => filter_subset _ _
  have hvv' : ∀ v' ∈ W, v ≠ v' := fun v' hv' e => hvW (e ▸ hv')
  -- the weighting
  let ψ1 : Finset V → ℝ :=
    (𝒜.map fun p => (p.2 / (#(WA p.1) : ℝ)) • ∑ v' ∈ WA p.1, Φ1 v' p.1).sum
  let ψ2 : Finset V → ℝ :=
    (ℬ.map fun p => (p.2.2 / (#(WB p.1 p.2.1) : ℝ)) • ∑ v' ∈ WB p.1 p.2.1, Φ2 v' p.1 p.2.1).sum
  have hload1 : ∀ a b, a ≠ b → load r G ψ1 a b = (𝒜.map fun p => (p.2 / #(WA p.1)) *
      ∑ v' ∈ WA p.1, target₁ (UA p.1) v v' a b).sum := by
    intro a b hab
    simp only [ψ1]
    rw [load_list_sum]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    rw [load_smul, load_sum]
    congr 1
    exact sum_congr rfl fun v' hv' => (hg1 p hp v' hv').2.1 a b hab
  have hload2 : ∀ a b, load r G ψ2 a b = (ℬ.map fun p => (p.2.2 / #(WB p.1 p.2.1)) *
      ∑ v' ∈ WB p.1 p.2.1, target₂ v v' p.1 p.2.1 a b).sum := by
    intro a b
    simp only [ψ2]
    rw [load_list_sum]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    rw [load_smul, load_sum]
    congr 1
    exact sum_congr rfl fun v' hv' => (hg2 p hp v' hv').2.1 a b
  refine ⟨ψ1 + ψ2, ?_, ?_, ?_, ?_, ?_⟩
  · -- zero-sum
    rw [total_add]
    simp only [ψ1, ψ2]
    rw [total_list_sum, total_list_sum, list_sum_eq_zero, list_sum_eq_zero, add_zero]
    · intro p hp
      rw [total_smul, total_sum, sum_eq_zero fun v' hv' => (hg2 p hp v' hv').1, mul_zero]
    · intro p hp
      rw [total_smul, total_sum, sum_eq_zero fun v' hv' => (hg1 p hp v' hv').1, mul_zero]
  · -- A1
    intro u hu
    have hvu : v ≠ u := G.ne_of_adj hu
    rw [load_add, hload1 v u hvu, hload2, (hid u hu).1, splitValue]
    congr 1
    · refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
      have : ∀ v' ∈ WA p.1, target₁ (UA p.1) v v' v u = ind (u ∈ UA p.1) := by
        intro v' hv'
        have hne := hvv' v' (hWA_W p hp hv')
        unfold target₁
        rw [ind_pos rfl, ind_neg (hvUA p hp), ind_neg hne, ind_neg (Ne.symm hvu)]
        ring
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul, termA_eq]
      field_simp [(hWA_pos p hp).ne']
      rfl
    · refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
      obtain ⟨a1, a2, _, _⟩ := hB_adj p hp
      have : ∀ v' ∈ WB p.1 p.2.1, target₂ v v' p.1 p.2.1 v u =
          ind (u = p.1) - ind (u = p.2.1) := by
        intro v' hv'
        have hne := hvv' v' (hWB_W p hp hv')
        unfold target₂
        rw [ind_pos rfl, ind_neg (G.ne_of_adj a1), ind_neg (G.ne_of_adj a2), ind_neg hne]
        ring
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul, termB_eq]
      field_simp [(hWB_pos p hp).ne']
  · -- A2
    intro a b hab hcond
    rw [load_add, hload1 a b (G.ne_of_adj hab), hload2]
    rw [list_sum_eq_zero, list_sum_eq_zero, add_zero]
    · intro p hp
      obtain ⟨a1, a2, _, _⟩ := hB_adj p hp
      rw [sum_eq_zero, mul_zero]
      intro v' hv'
      have hv'W := hWB_W p hp hv'
      unfold target₂
      rcases hcond with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
      · rw [ind_neg h2, ind_neg (show ¬ a = v' from fun e => h1 (e ▸ hv'W)), ind_neg h4,
          ind_neg (show ¬ b = v' from fun e => h3 (e ▸ hv'W))]
        ring
      · rw [ind_neg (show ¬ a = p.1 from fun e => h1 (e ▸ a1)),
          ind_neg (show ¬ a = p.2.1 from fun e => h1 (e ▸ a2)),
          ind_neg (show ¬ b = p.1 from fun e => h2 (e ▸ a1)),
          ind_neg (show ¬ b = p.2.1 from fun e => h2 (e ▸ a2))]
        ring
    · intro p hp
      rw [sum_eq_zero, mul_zero]
      intro v' hv'
      have hv'W := hWA_W p hp hv'
      unfold target₁
      rcases hcond with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
      · rw [ind_neg h2, ind_neg (show ¬ a = v' from fun e => h1 (e ▸ hv'W)), ind_neg h4,
          ind_neg (show ¬ b = v' from fun e => h3 (e ▸ hv'W))]
        ring
      · rw [ind_neg (show a ∉ UA p.1 from fun e => h1 (hUA_adj p hp a e)),
          ind_neg (show b ∉ UA p.1 from fun e => h2 (hUA_adj p hp b e))]
        ring
  · -- A3
    intro u w huw huW hvw
    have huv : u ≠ v := fun e => hvW (e ▸ huW)
    rw [load_add, hload1 u w (G.ne_of_adj huw), hload2]
    have e1 : (𝒜.map fun p => (p.2 / #(WA p.1)) *
        ∑ v' ∈ WA p.1, target₁ (UA p.1) v v' u w).sum =
        (𝒜.map fun p => -(p.2 / #(WA p.1)) * (ind (u ∈ WA p.1) * ind (w ∈ UA p.1))).sum := by
      refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
      have : ∀ v' ∈ WA p.1, target₁ (UA p.1) v v' u w = -(ind (u = v') * ind (w ∈ UA p.1)) := by
        intro v' _
        unfold target₁
        rw [ind_neg huv, ind_neg (hWUA p hp u huW)]
        ring
      rw [sum_congr rfl this, sum_neg_distrib, ← sum_mul]
      have hs : ∑ v' ∈ WA p.1, ind (u = v') = ind (u ∈ WA p.1) := by
        unfold ind
        rw [sum_ite_eq]
      rw [hs]
      ring
    have e2 : (ℬ.map fun p => (p.2.2 / #(WB p.1 p.2.1)) *
        ∑ v' ∈ WB p.1 p.2.1, target₂ v v' p.1 p.2.1 u w).sum =
        (ℬ.map fun p => (p.2.2 / #(WB p.1 p.2.1)) *
          (ind (u ∈ WB p.1 p.2.1) * (ind (w = p.2.1) - ind (w = p.1)))).sum := by
      refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
      obtain ⟨a1, a2, _, _⟩ := hB_adj p hp
      have : ∀ v' ∈ WB p.1 p.2.1, target₂ v v' p.1 p.2.1 u w =
          ind (u = v') * (ind (w = p.2.1) - ind (w = p.1)) := by
        intro v' _
        unfold target₂
        rw [ind_neg huv, ind_neg (show ¬ u = p.1 from fun e => hWnadj u huW (e ▸ a1)),
          ind_neg (show ¬ u = p.2.1 from fun e => hWnadj u huW (e ▸ a2))]
        ring
      rw [sum_congr rfl this, ← sum_mul]
      have hs : ∑ v' ∈ WB p.1 p.2.1, ind (u = v') = ind (u ∈ WB p.1 p.2.1) := by
        unfold ind
        rw [sum_ite_eq]
      rw [hs]
    rw [e1, e2, (hid w hvw).2, splitAbs]
    refine (abs_add_le _ _).trans ?_
    rw [show ∀ x : ℝ, 2 * x / #W = 2 / #W * x from fun x => by ring, mul_add]
    refine add_le_add ?_ ?_
    · refine (abs_list_sum_le _ _).trans ?_
      rw [← List.sum_map_mul_left]
      refine List.sum_le_sum fun p hp => ?_
      rw [termA_eq, abs_mul, abs_mul, abs_mul, abs_neg, abs_div, Nat.abs_cast,
        abs_of_nonneg (ind_nonneg _), abs_of_nonneg (ind_nonneg _)]
      have h1 : ind (u ∈ WA p.1) ≤ 1 := by unfold ind; split_ifs <;> norm_num
      have h2 := hWA_inv p hp
      have h3 := ind_nonneg (w ∈ (univ.erase j).image p.1)
      calc |p.2| / #(WA p.1) * (ind (u ∈ WA p.1) * ind (w ∈ UA p.1))
          ≤ |p.2| / #(WA p.1) * ind (w ∈ UA p.1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_of_le_one_left h3 h1
        _ = |p.2| * ind (w ∈ UA p.1) * (1 / #(WA p.1)) := by ring
        _ ≤ |p.2| * ind (w ∈ UA p.1) * (2 / #W) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg _) h3)
        _ = 2 / #W * (|p.2| * ind (w ∈ (univ.erase j).image p.1)) := by ring
    · refine (abs_list_sum_le _ _).trans ?_
      rw [← List.sum_map_mul_left]
      refine List.sum_le_sum fun p hp => ?_
      rw [termB_eq, abs_mul, abs_mul, abs_mul, abs_div, Nat.abs_cast,
        abs_of_nonneg (ind_nonneg _), abs_sub_comm (ind (w = p.2.1))]
      have h1 : ind (u ∈ WB p.1 p.2.1) ≤ 1 := by unfold ind; split_ifs <;> norm_num
      have h2 := hWB_inv p hp
      have h3 := abs_nonneg (ind (w = p.1) - ind (w = p.2.1))
      calc |p.2.2| / #(WB p.1 p.2.1) * (ind (u ∈ WB p.1 p.2.1) * |ind (w = p.1) - ind (w = p.2.1)|)
          ≤ |p.2.2| / #(WB p.1 p.2.1) * |ind (w = p.1) - ind (w = p.2.1)| := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_of_le_one_left h3 h1
        _ = |p.2.2| * |ind (w = p.1) - ind (w = p.2.1)| * (1 / #(WB p.1 p.2.1)) := by ring
        _ ≤ |p.2.2| * |ind (w = p.1) - ind (w = p.2.1)| * (2 / #W) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg _) h3)
        _ = 2 / #W * (|p.2.2| * |ind (w = p.1) - ind (w = p.2.1)|) := by ring
  · -- A4
    intro K hK
    have hKc := (SimpleGraph.mem_cliqueFinset_iff.1 hK).1
    -- at most one vertex of `K` in part `j`
    have hKj : ∀ x ∈ K, ∀ y ∈ K, part x = part y → x = y := fun x hx y hy h =>
      injOn_part_of_isClique hG hKc hx hy h
    obtain ⟨F, hF⟩ : ∃ F : ℝ, F = ind (v ∈ K) + 2 / #W * ind (v ∉ K ∧ (K ∩ W).Nonempty) :=
      ⟨_, rfl⟩
    have hF0 : 0 ≤ F := by
      rw [hF]
      exact add_nonneg (ind_nonneg _) (mul_nonneg (by positivity) (ind_nonneg _))
    -- the bound in terms of `F`
    obtain ⟨C, hC⟩ : ∃ C : ℝ, C = n * ∑ u ∈ K with G.Adj v u, |z u| +
        2 * ∑ u ∈ G.neighborFinset v, |z u| := ⟨_, rfl⟩
    have hmove : moveBound G part n v z W K = F * (2 * n * C / k G part univ) := by
      unfold moveBound
      simp only [← hC]
      rw [hF]
      by_cases h1 : v ∈ K
      · rw [if_pos h1, ind_pos h1, ind_neg (fun h => h.1 h1)]
        ring
      · rw [if_neg h1, ind_neg h1]
        by_cases h2 : (K ∩ W).Nonempty
        · rw [if_pos h2, ind_pos ⟨h1, h2⟩]
          field_simp
          ring
        · rw [if_neg h2, ind_neg (fun h => h2 h.2)]
          ring
    -- the vertex `v'` contributes only if `v ∈ K` or `v' ∈ K`
    have hcount : ∀ S : Finset V, S ⊆ W → (#W : ℝ) ≤ 2 * #S → 0 < (#S : ℝ) →
        (∑ v' ∈ S, ind (v ∈ K ∨ (v ∉ K ∧ v' ∈ K))) / #S ≤ F := by
      intro S hSW hSW2 hS
      rw [hF]
      by_cases h1 : v ∈ K
      · have e : ∀ v' ∈ S, ind (v ∈ K ∨ (v ∉ K ∧ v' ∈ K)) = 1 := fun _ _ => ind_pos (Or.inl h1)
        rw [sum_congr rfl e, sum_const, nsmul_eq_mul, mul_one, div_self hS.ne', ind_pos h1,
          ind_neg (fun h => h.1 h1), mul_zero, add_zero]
      · have e : ∀ v' ∈ S, ind (v ∈ K ∨ (v ∉ K ∧ v' ∈ K)) = ind (v' ∈ K) := by
          intro v' _
          unfold ind
          by_cases h : v' ∈ K
          · rw [if_pos (Or.inr ⟨h1, h⟩), if_pos h]
          · rw [if_neg (by tauto), if_neg h]
        rw [sum_congr rfl e, ind_neg h1, zero_add]
        have hle : ∑ v' ∈ S, ind (v' ∈ K) ≤ ind (v ∉ K ∧ (K ∩ W).Nonempty) := by
          unfold ind
          rw [sum_boole]
          by_cases h2 : (K ∩ W).Nonempty
          · rw [if_pos ⟨h1, h2⟩]
            have : #{v' ∈ S | v' ∈ K} ≤ 1 := by
              rw [card_le_one]
              intro a ha b hb
              exact hKj a (mem_filter.1 ha).2 b (mem_filter.1 hb).2
                ((hWj a (hSW (mem_filter.1 ha).1)).trans (hWj b (hSW (mem_filter.1 hb).1)).symm)
            exact_mod_cast this
          · rw [if_neg (fun h => h2 h.2)]
            have : ({v' ∈ S | v' ∈ K} : Finset V) = ∅ := by
              rw [filter_eq_empty_iff]
              intro a ha haK
              exact h2 ⟨a, mem_inter.2 ⟨haK, hSW ha⟩⟩
            rw [this, card_empty]
            norm_num
        have hS2 : 1 / (#S : ℝ) ≤ 2 / #W := by
          rw [div_le_div_iff₀ hS hWpos]
          linarith
        calc (∑ v' ∈ S, ind (v' ∈ K)) / #S ≤ ind (v ∉ K ∧ (K ∩ W).Nonempty) / #S :=
              div_le_div_of_nonneg_right hle hS.le
          _ = ind (v ∉ K ∧ (K ∩ W).Nonempty) * (1 / #S) := by ring
          _ ≤ ind (v ∉ K ∧ (K ∩ W).Nonempty) * (2 / #W) :=
              mul_le_mul_of_nonneg_left hS2 (ind_nonneg _)
          _ = 2 / #W * ind (v ∉ K ∧ (K ∩ W).Nonempty) := by ring
    -- notation for the bound
    obtain ⟨SK, hSK⟩ : ∃ SK : Finset V, SK = K.filter (G.Adj v ·) := ⟨_, rfl⟩
    obtain ⟨N, hN⟩ : ∃ N : Finset V, N = G.neighborFinset v := ⟨_, rfl⟩
    have hSKadj : ∀ u ∈ SK, G.Adj v u := fun u hu => by
      rw [hSK] at hu
      exact (mem_filter.1 hu).2
    have hNadj : ∀ u ∈ N, G.Adj v u := fun u hu => by
      rw [hN] at hu
      simpa using hu
    have hk : (0 : ℝ) ≤ 2 * n / k G part univ := by positivity
    -- the transversal part
    have hp1 : ∀ p ∈ 𝒜, |p.2 / #(WA p.1) * ∑ v' ∈ WA p.1, Φ1 v' p.1 K| ≤
        F * (2 * n / k G part univ) * (n * ∑ u ∈ SK, |p.2| * ind (u ∈ UA p.1) +
          2 * ∑ u ∈ N, |p.2| * ind (u ∈ UA p.1)) := by
      intro p hp
      obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * n ^ 2 / k G part univ * #(K ∩ UA p.1) +
          2 * r * n / k G part univ := ⟨_, rfl⟩
      have hM0 : 0 ≤ M := by rw [hM]; positivity
      have hper : ∀ v' ∈ WA p.1, |Φ1 v' p.1 K| ≤ ind (v ∈ K ∨ (v ∉ K ∧ v' ∈ K)) * M := by
        intro v' hv'
        refine ((hg1 p hp v' hv').2.2 K hK).trans ?_
        by_cases hc : v ∈ K ∨ (v ∉ K ∧ v' ∈ K)
        · rw [ind_pos hc, one_mul, hM]
          have t1 : (0 : ℝ) ≤ 2 * n ^ 2 / k G part univ * #(K ∩ UA p.1) := by positivity
          have t2 : (0 : ℝ) ≤ 2 * r * n / k G part univ := by positivity
          split_ifs with h1 h2
          · rw [h1.1, Nat.cast_one, mul_one]
            linarith
          · linarith
          · linarith
        · rw [ind_neg hc, zero_mul]
          have h1 : #(K ∩ {v, v'}) ≠ 1 := by
            intro h
            obtain ⟨x, hx⟩ := card_pos.1 (by rw [h]; norm_num : 0 < #(K ∩ {v, v'}))
            simp only [mem_inter, mem_insert, mem_singleton] at hx
            rcases hx with ⟨hxK, rfl | rfl⟩
            · exact hc (Or.inl hxK)
            · by_cases hvK : v ∈ K
              · exact hc (Or.inl hvK)
              · exact hc (Or.inr ⟨hvK, hxK⟩)
          rw [if_neg (fun h => h1 h.2), if_neg (fun h => h1 h.2)]
      have hKU : (#(K ∩ UA p.1) : ℝ) = ∑ u ∈ SK, ind (u ∈ UA p.1) := by
        unfold ind
        rw [sum_boole]
        congr 2
        ext u
        simp only [mem_inter, mem_filter, hSK]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, hUA_adj p hp u h2⟩, h2⟩
        · rintro ⟨⟨h1, _⟩, h2⟩
          exact ⟨h1, h2⟩
      have hrU : (r : ℝ) ≤ 2 * ∑ u ∈ N, ind (u ∈ UA p.1) := by
        unfold ind
        rw [sum_boole]
        have : ({u ∈ N | u ∈ UA p.1} : Finset V) = UA p.1 := by
          ext u
          simp only [mem_filter]
          constructor
          · exact fun h => h.2
          · intro h
            refine ⟨?_, h⟩
            rw [hN]
            simpa using hUA_adj p hp u h
        rw [this, hUA_card p hp, Nat.cast_sub (by omega), Nat.cast_one]
        linarith
      have hwa := hWA p hp
      have hwapos := hWA_pos p hp
      calc |p.2 / #(WA p.1) * ∑ v' ∈ WA p.1, Φ1 v' p.1 K|
          ≤ |p.2| / #(WA p.1) * ∑ v' ∈ WA p.1, ind (v ∈ K ∨ (v ∉ K ∧ v' ∈ K)) * M := by
            rw [abs_mul, abs_div, Nat.abs_cast]
            exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hper))
              (by positivity)
        _ = |p.2| * ((∑ v' ∈ WA p.1, ind (v ∈ K ∨ (v ∉ K ∧ v' ∈ K))) / #(WA p.1)) * M := by
            rw [← sum_mul]
            ring
        _ ≤ |p.2| * F * M := by
            refine mul_le_mul_of_nonneg_right ?_ hM0
            exact mul_le_mul_of_nonneg_left (hcount _ (hWA_W p hp) hwa hwapos) (abs_nonneg _)
        _ = F * (2 * n / k G part univ) * (|p.2| * (n * #(K ∩ UA p.1) + r)) := by
            rw [hM]
            ring
        _ ≤ F * (2 * n / k G part univ) *
              (|p.2| * (n * ∑ u ∈ SK, ind (u ∈ UA p.1) + 2 * ∑ u ∈ N, ind (u ∈ UA p.1))) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hF0 hk)
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [hKU]
            linarith
        _ = _ := by
            rw [← mul_sum, ← mul_sum]
            ring
    -- the transfer part
    have hp2 : ∀ p ∈ ℬ, |p.2.2 / #(WB p.1 p.2.1) * ∑ v' ∈ WB p.1 p.2.1, Φ2 v' p.1 p.2.1 K| ≤
        F * (2 * n / k G part univ) *
          (n * ∑ u ∈ SK, |p.2.2| * |ind (u = p.1) - ind (u = p.2.1)| +
            2 * ∑ u ∈ N, |p.2.2| * |ind (u = p.1) - ind (u = p.2.1)|) := by
      intro p hp
      obtain ⟨a1, a2, hpp, hne⟩ := hB_adj p hp
      have hSKpair : ∑ u ∈ SK, |ind (u = p.1) - ind (u = p.2.1)| = #(K ∩ {p.1, p.2.1}) := by
        have e : ∀ u ∈ SK, |ind (u = p.1) - ind (u = p.2.1)| =
            ind (u ∈ ({p.1, p.2.1} : Finset V)) := by
          intro u _
          by_cases h1 : u = p.1
          · subst h1
            simp [ind, hne]
          · by_cases h2 : u = p.2.1
            · subst h2
              simp [ind, h1]
            · simp [ind, h1, h2]
        rw [sum_congr rfl e]
        unfold ind
        rw [sum_boole]
        congr 2
        ext u
        simp only [mem_filter, mem_inter, hSK, mem_insert, mem_singleton]
        constructor
        · rintro ⟨⟨h1, _⟩, h2⟩
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨⟨h1, ?_⟩, h2⟩
          rcases h2 with rfl | rfl
          exacts [a1, a2]
      obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * n ^ 2 / k G part univ *
          ∑ u ∈ SK, |ind (u = p.1) - ind (u = p.2.1)| := ⟨_, rfl⟩
      have hM0 : 0 ≤ M := by
        rw [hM]
        exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _)
      have hper : ∀ v' ∈ WB p.1 p.2.1, |Φ2 v' p.1 p.2.1 K| ≤
          ind (v ∈ K ∨ (v ∉ K ∧ v' ∈ K)) * M := by
        intro v' hv'
        refine ((hg2 p hp v' hv').2.2 K hK).trans ?_
        have hv'j := hWj v' (hWB_W p hp hv')
        split_ifs with hc
        · have hsplit : #(K ∩ {v, v', p.1, p.2.1}) ≤ #(K ∩ {v, v'}) + #(K ∩ {p.1, p.2.1}) := by
            refine (card_le_card ?_).trans (card_union_le _ _)
            intro x hx
            simp only [mem_inter, mem_insert, mem_singleton, mem_union] at hx ⊢
            tauto
          have b1 := card_inter_pair_le_one hKj (hv.trans hv'j.symm)
          have b2 := card_inter_pair_le_one hKj hpp
          have c1 : #(K ∩ {v, v'}) = 1 := by omega
          have c2 : #(K ∩ {p.1, p.2.1}) = 1 := by omega
          have hvK : v ∈ K ∨ (v ∉ K ∧ v' ∈ K) := by
            obtain ⟨x, hx⟩ := card_pos.1 (by rw [c1]; norm_num : 0 < #(K ∩ {v, v'}))
            simp only [mem_inter, mem_insert, mem_singleton] at hx
            rcases hx with ⟨hxK, rfl | rfl⟩
            · exact Or.inl hxK
            · by_cases h : v ∈ K
              · exact Or.inl h
              · exact Or.inr ⟨h, hxK⟩
          rw [ind_pos hvK, one_mul, hM, hSKpair, c2, Nat.cast_one, mul_one]
        · exact mul_nonneg (ind_nonneg _) hM0
      have hwb := hWB p hp
      have hwbpos := hWB_pos p hp
      have t : 0 ≤ ∑ u ∈ N, |ind (u = p.1) - ind (u = p.2.1)| :=
        sum_nonneg fun _ _ => abs_nonneg _
      calc |p.2.2 / #(WB p.1 p.2.1) * ∑ v' ∈ WB p.1 p.2.1, Φ2 v' p.1 p.2.1 K|
          ≤ |p.2.2| / #(WB p.1 p.2.1) *
              ∑ v' ∈ WB p.1 p.2.1, ind (v ∈ K ∨ (v ∉ K ∧ v' ∈ K)) * M := by
            rw [abs_mul, abs_div, Nat.abs_cast]
            exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hper))
              (by positivity)
        _ = |p.2.2| * ((∑ v' ∈ WB p.1 p.2.1, ind (v ∈ K ∨ (v ∉ K ∧ v' ∈ K))) /
              #(WB p.1 p.2.1)) * M := by
            rw [← sum_mul]
            ring
        _ ≤ |p.2.2| * F * M := by
            refine mul_le_mul_of_nonneg_right ?_ hM0
            exact mul_le_mul_of_nonneg_left (hcount _ (hWB_W p hp) hwb hwbpos) (abs_nonneg _)
        _ = F * (2 * n / k G part univ) *
              (|p.2.2| * (n * ∑ u ∈ SK, |ind (u = p.1) - ind (u = p.2.1)|)) := by
            rw [hM]
            ring
        _ ≤ F * (2 * n / k G part univ) *
              (|p.2.2| * (n * ∑ u ∈ SK, |ind (u = p.1) - ind (u = p.2.1)| +
                2 * ∑ u ∈ N, |ind (u = p.1) - ind (u = p.2.1)|)) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hF0 hk)
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            linarith
        _ = _ := by
            rw [← mul_sum, ← mul_sum]
            ring
    -- assembling
    have hψK : (ψ1 + ψ2) K =
        (𝒜.map fun p => p.2 / #(WA p.1) * ∑ v' ∈ WA p.1, Φ1 v' p.1 K).sum +
          (ℬ.map fun p => p.2.2 / #(WB p.1 p.2.1) *
            ∑ v' ∈ WB p.1 p.2.1, Φ2 v' p.1 p.2.1 K).sum := by
      simp only [ψ1, ψ2, Pi.add_apply]
      rw [list_sum_apply, list_sum_apply]
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have habs : ∀ u, G.Adj v u → (𝒜.map fun p => |p.2| * ind (u ∈ UA p.1)).sum +
        (ℬ.map fun p => |p.2.2| * |ind (u = p.1) - ind (u = p.2.1)|).sum = |z u| := by
      intro u hu
      rw [(hid u hu).2, splitAbs]
      congr 1
      · refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
        rw [termA_eq, abs_mul, abs_of_nonneg (ind_nonneg _)]
      · refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
        rw [termB_eq, abs_mul]
    rw [hmove, hψK]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add ((abs_list_sum_le _ _).trans (List.sum_le_sum hp1))
      ((abs_list_sum_le _ _).trans (List.sum_le_sum hp2))).trans (le_of_eq ?_)
    simp only [List.sum_map_mul_left, mul_add, List.sum_map_add, list_sum_finset_sum]
    rw [hC]
    have e1 : ∑ u ∈ K with G.Adj v u, |z u| = ∑ u ∈ SK,
        ((𝒜.map fun p => |p.2| * ind (u ∈ UA p.1)).sum +
          (ℬ.map fun p => |p.2.2| * |ind (u = p.1) - ind (u = p.2.1)|).sum) := by
      rw [← hSK]
      exact sum_congr rfl fun u hu => (habs u (hSKadj u hu)).symm
    have e2 : ∑ u ∈ G.neighborFinset v, |z u| = ∑ u ∈ N,
        ((𝒜.map fun p => |p.2| * ind (u ∈ UA p.1)).sum +
          (ℬ.map fun p => |p.2.2| * |ind (u = p.1) - ind (u = p.2.1)|).sum) := by
      rw [← hN]
      exact sum_congr rfl fun u hu => (habs u (hNadj u hu)).symm
    rw [e1, e2, sum_add_distrib, sum_add_distrib]
    ring
end Montgomery
