-- Prove2me | solution 1 for MSTCuts2027.Parallel.Impl.tree_root_proxy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:39:36.955229+00:00
-- url     : https://prove2.me/submissions/c233bd75-2356-44de-8967-ff6066adc844

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
import Theorems.hex_88.hex_af.Thm_MSTCuts2027_Parallel_triangle_cut_dichotomy

open MSTCuts2027.Parallel Prog

private theorem lam_triangle {V : Type} [Fintype V] [DecidableEq V] (F : Finset V → ℝ)
    {x u v : V} (hxu : x ≠ u) : min (lam F x v) (lam F u v) ≤ lam F x u := by
  obtain ⟨E, hE⟩ := exists_isMincut F hxu
  rw [lam_eq_of_isMincut F hE]
  have h1 := hE.1
  by_cases hs : Separates E x v
  · exact (min_le_left _ _).trans (lam_le_of_separates F hs)
  · have : Separates E u v := by unfold Separates at *; tauto
    exact (min_le_right _ _).trans (lam_le_of_separates F this)

private theorem elim_math {V : Type} [Fintype V] [DecidableEq V] (F : Finset V → ℝ)
    (hF : IsSymmetricCutFunction F) {u v x : V} {C : Finset V} (hC : IsMincut F u v C)
    (hside : x ∈ C ↔ u ∈ C) (hxu : x ≠ u) (hxv : x ≠ v) :
    (IsMincut F x v C ∨ ∀ D, IsMincut F x u D → IsMincut F x v D) ∧
      lam F x v ≤ lam F x u ∧ lam F x v ≤ lam F u v := by
  rcases triangle_cut_dichotomy F hF u v x hxu hxv C hC hside with ⟨⟨h1, h2⟩, -⟩ | ⟨⟨h1, h2⟩, -⟩
  · refine ⟨Or.inl h2, ?_, h1.le⟩
    have := lam_triangle F (v := v) hxu
    rw [h1, min_self] at this; rw [h1]; exact this
  · refine ⟨Or.inr fun D hD => (h2 D).2 hD, ?_, h1.le⟩
    obtain ⟨E, hE⟩ := exists_isMincut F hxu
    have hE' := (h2 E).2 hE
    rw [lam_eq_of_isMincut F hE', lam_eq_of_isMincut F hE]

private def PX {n : ℕ} (F : Finset (Fin n) → ℝ) (x : Fin n) (C : Set (Finset (Fin n)))
    (B : Fin n → Prop) (a : Fin n) : Prop :=
  B a ∧ (∀ v, B v → (∃ D ∈ C, IsMincut F x v D) ∨ ∀ D, IsMincut F x a D → IsMincut F x v D) ∧
  (∀ v, B v → lam F x v ≤ lam F x a)

private theorem px_congr {n : ℕ} {F : Finset (Fin n) → ℝ} {x : Fin n} {C : Set (Finset (Fin n))}
    {B B' : Fin n → Prop} {a : Fin n} (h : ∀ w, B w ↔ B' w) (hp : PX F x C B a) : PX F x C B' a :=
  ⟨(h a).1 hp.1, fun v hv => hp.2.1 v ((h v).2 hv), fun v hv => hp.2.2 v ((h v).2 hv)⟩

private theorem px_merge {n : ℕ} {F : Finset (Fin n) → ℝ} (hF : IsSymmetricCutFunction F)
    {x u v : Fin n} {C : Set (Finset (Fin n))} {B1 B2 : Fin n → Prop} {K : Finset (Fin n)}
    (hK : IsMincut F u v K) (hKC : K ∈ C) (hside : x ∈ K ↔ u ∈ K) (hxu : x ≠ u) (hxv : x ≠ v)
    (h1 : PX F x C B1 u) (h2 : PX F x C B2 v) : PX F x C (fun w => B1 w ∨ B2 w) u := by
  obtain ⟨hm, hl, -⟩ := elim_math F hF hK hside hxu hxv
  refine ⟨Or.inl h1.1, ?_, ?_⟩
  · rintro v' (hv' | hv')
    · exact h1.2.1 v' hv'
    · rcases h2.2.1 v' hv' with h | hall
      · exact Or.inl h
      · rcases hm with hKm | hcon
        · exact Or.inl ⟨K, hKC, hall K hKm⟩
        · exact Or.inr fun D hD => hall D (hcon D hD)
  · rintro v' (hv' | hv')
    · exact h1.2.2 v' hv'
    · exact (h2.2.2 v' hv').trans hl

private def InBlk {n : ℕ} (L : List (Fin n)) (j i : ℕ) (v : Fin n) : Prop :=
  ∃ k, ∃ hk : k < L.length, k / 2 ^ j = i ∧ L[k] = v

private theorem div_lt_roundSize {k s : ℕ} (hk : k < s) (j : ℕ) : k / 2 ^ j < roundSize s j := by
  rw [roundSize_eq]
  have hb : 0 < 2 ^ j := by positivity
  have h1 : (k + 2 ^ j) / 2 ^ j = k / 2 ^ j + 1 := Nat.add_div_right k hb
  have h2 : (k + 2 ^ j) / 2 ^ j ≤ (s + 2 ^ j - 1) / 2 ^ j := Nat.div_le_div_right (by omega)
  omega

private theorem inBlk_succ {n : ℕ} (L : List (Fin n)) (j i : ℕ) (w : Fin n) :
    InBlk L (j + 1) i w ↔ InBlk L j (2 * i) w ∨ InBlk L j (2 * i + 1) w := by
  have hd : ∀ k, k / 2 ^ (j + 1) = k / 2 ^ j / 2 := fun k => by
    rw [Nat.div_div_eq_div_mul, pow_succ]
  constructor
  · rintro ⟨k, hk, hki, rfl⟩
    rw [hd] at hki
    have : k / 2 ^ j = 2 * i ∨ k / 2 ^ j = 2 * i + 1 := by omega
    rcases this with h | h
    · exact Or.inl ⟨k, hk, h, rfl⟩
    · exact Or.inr ⟨k, hk, h, rfl⟩
  · rintro (⟨k, hk, hki, rfl⟩ | ⟨k, hk, hki, rfl⟩) <;> refine ⟨k, hk, ?_, rfl⟩ <;> rw [hd] <;> omega

private theorem fin_of_cast {n : ℕ} {u a : Fin n} (h : ((u : ℕ) : ℤ) = ((a : ℕ) : ℤ)) : u = a :=
  Fin.ext (by exact_mod_cast h)

theorem solution : ∀ (n : ℕ) (F : Finset (Fin n) → ℝ), IsSymmetricCutFunction F →
    ∀ (σ : Store ℝ) (x : Fin n) (l : ℕ) (L : List (Fin n)) (a : Fin n),
    L ≠ [] → L.Nodup → x ∉ L → IsRecursionTree σ.mem x l L → TableOK F σ L.toFinset →
    σ.mem (treeAddr n x l (Nat.clog 2 L.length) 0) = ((a : ℕ) : ℤ) →
    IsProxyEdge F x L.toFinset (storedCover σ L.toFinset) a := by
  intro n F hF σ x l L a hne hnd hx htree htab hroot
  set C := storedCover σ L.toFinset with hC
  have hlen : 1 ≤ L.length := by
    rcases L with _ | ⟨_, _⟩
    · exact absurd rfl hne
    · simp
  have claim : ∀ j, j ≤ Nat.clog 2 L.length → ∀ i < roundSize L.length j,
      ∃ a : Fin n, σ.mem (treeAddr n x l j i) = ((a : ℕ) : ℤ) ∧ PX F x C (InBlk L j i) a := by
    intro j
    induction j with
    | zero =>
      intro _ i hi
      have hi' : i < L.length := hi
      refine ⟨L[i], htree.1 i hi', ⟨⟨i, hi', by simp, rfl⟩, ?_, ?_⟩⟩
      · rintro v ⟨k, hk, hki, rfl⟩
        simp only [pow_zero, Nat.div_one] at hki
        subst hki
        exact Or.inr fun D hD => hD
      · rintro v ⟨k, hk, hki, rfl⟩
        simp only [pow_zero, Nat.div_one] at hki
        subst hki
        exact le_rfl
    | succ j ih =>
      intro hj i hi
      have hT := htree.2 j (by omega)
      have hrs : roundSize L.length (j + 1) = (roundSize L.length j + 1) / 2 := rfl
      by_cases hpair : 2 * i + 1 < roundSize L.length j
      · obtain ⟨u, v, p, hu, hv, hp, hs⟩ := hT.1 i hpair
        obtain ⟨a1, ha1, hp1⟩ := ih (by omega) (2 * i) (by omega)
        obtain ⟨a2, ha2, hp2⟩ := ih (by omega) (2 * i + 1) hpair
        have hua : u = a1 := fin_of_cast (hu.symm.trans ha1)
        have hva : v = a2 := fin_of_cast (hv.symm.trans ha2)
        subst hua hva
        obtain ⟨k1, hk1, hk1i, hk1u⟩ := hp1.1
        obtain ⟨k2, hk2, hk2i, hk2v⟩ := hp2.1
        have huL : u ∈ L := hk1u ▸ List.getElem_mem hk1
        have hvL : v ∈ L := hk2v ▸ List.getElem_mem hk2
        have huv : u ≠ v := by
          intro h
          have : L[k1] = L[k2] := hk1u.trans (h.trans hk2v.symm)
          have := (hnd.getElem_inj_iff).1 this
          subst this
          omega
        have hxu : x ≠ u := fun h => hx (h ▸ huL)
        have hxv : x ≠ v := fun h => hx (h ▸ hvL)
        obtain ⟨p', hp', -, -, hK, -⟩ := htab u (List.mem_toFinset.2 huL) v (List.mem_toFinset.2 hvL) huv
        have hpp : p = p' := by exact_mod_cast hp.symm.trans hp'
        subst hpp
        have hKC : cutAt n σ.mem p ∈ C :=
          ⟨u, List.mem_toFinset.2 huL, v, List.mem_toFinset.2 hvL, huv, p, hp, rfl⟩
        have hmem := mem_cutAt (n := n) σ.mem p
        unfold survivor at hs
        split_ifs at hs with hc
        · have hside : x ∈ cutAt n σ.mem p ↔ u ∈ cutAt n σ.mem p := by
            rw [hmem, hmem]; exact hc
          refine ⟨u, hs, px_congr (fun w => (inBlk_succ L j i w).symm) ?_⟩
          exact px_merge hF hK hKC hside hxu hxv hp1 hp2
        · have hside : x ∈ cutAt n σ.mem p ↔ v ∈ cutAt n σ.mem p := by
            have hsep := hK.1
            rw [hmem, hmem]
            unfold Separates at hsep
            rw [hmem, hmem] at hsep
            tauto
          refine ⟨v, hs, px_congr (B := fun w => InBlk L j (2 * i + 1) w ∨ InBlk L j (2 * i) w)
            (fun w => ((inBlk_succ L j i w).trans Or.comm).symm) ?_⟩
          exact px_merge hF ((isMincut_comm F u v _).1 hK) hKC hside hxv hxu hp2 hp1
      · have hodd : roundSize L.length j = 2 * i + 1 := by omega
        have h1 : 1 < roundSize L.length j := one_lt_roundSize hlen (by omega)
        have hcopy := hT.2 (by omega) h1
        rw [show roundSize L.length j / 2 = i by omega,
          show roundSize L.length j - 1 = 2 * i by omega] at hcopy
        obtain ⟨a1, ha1, hp1⟩ := ih (by omega) (2 * i) (by omega)
        refine ⟨a1, hcopy.trans ha1, px_congr (fun w => ?_) hp1⟩
        rw [inBlk_succ]
        constructor
        · exact Or.inl
        · rintro (h | ⟨k, hk, hki, -⟩)
          · exact h
          · have := div_lt_roundSize hk j
            omega
  obtain ⟨a', ha', hpx⟩ := claim _ le_rfl 0 (by rw [roundSize_clog hlen]; omega)
  have haa : a' = a := fin_of_cast (ha'.symm.trans hroot)
  subst haa
  have hB : ∀ w, InBlk L (Nat.clog 2 L.length) 0 w ↔ w ∈ L.toFinset := by
    intro w
    rw [List.mem_toFinset, List.mem_iff_getElem]
    constructor
    · rintro ⟨k, hk, -, h⟩; exact ⟨k, hk, h⟩
    · rintro ⟨k, hk, h⟩
      refine ⟨k, hk, Nat.div_eq_of_lt ?_, h⟩
      exact lt_of_lt_of_le hk (Nat.le_pow_clog (by norm_num) _)
  have hpx' := px_congr hB hpx
  exact ⟨hpx'.1, hpx'.2.1, hpx'.2.2⟩
