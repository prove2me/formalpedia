-- Prove2me | solution 1 for SparseWinLose.Bridge.thr_restricted
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:59:15.303478+00:00
-- url     : https://prove2.me/submissions/79bb1f64-d120-463c-9bcd-0e5065815ad8

import Mathlib
import Definitions.hex_f6.hex_ff.Def_SparseWinLose_Polymatrix
import Definitions.hex_7c.hex_2b.Def_SparseWinLose_ThrBridge
import Definitions.hex_7c.hex_6f.Def_HZTractability_IsThresholdSol

set_option autoImplicit false
namespace SparseWinLose.BridgePf
open SparseWinLose SparseWinLose.Bridge
open scoped BigOperators

lemma polyUtil_inl (n0 : ℕ) (adj : Fin n0 → Fin n0 → Bool) (σ : Fin (n0 + n0) ⊕ Fin (n0 + n0) → Fin 2 → ℝ)
    (v : Fin (n0 + n0)) (a : Fin 2) :
    polyUtil (thrPoly n0 adj) σ (Sum.inl v) a = ∑ u, ∑ b, compPay n0 adj v u a b * σ (Sum.inr u) b := by
  unfold polyUtil
  rw [Fintype.sum_sum_type]
  simp [thrPoly]

lemma polyUtil_inr (n0 : ℕ) (adj : Fin n0 → Fin n0 → Bool) (σ : Fin (n0 + n0) ⊕ Fin (n0 + n0) → Fin 2 → ℝ)
    (u : Fin (n0 + n0)) (a : Fin 2) :
    polyUtil (thrPoly n0 adj) σ (Sum.inr u) a = σ (Sum.inl u) a := by
  unfold polyUtil
  rw [Fintype.sum_sum_type]
  simp only [thrPoly]
  simp only [reduceCtorEq, if_false, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single u]
  · fin_cases a <;> simp [Fin.sum_univ_two]
  · intro b _ hb; simp [Ne.symm hb]
  · simp


section analysis
variable {n0 : ℕ} (adj : Fin n0 → Fin n0 → Bool)

lemma compPay_cc (v u : Fin n0) (a b : Fin 2) :
    compPay n0 adj (Fin.castAdd n0 v) (Fin.castAdd n0 u) a b =
      if adj u v = true then
        (if ∃ u' : Fin n0, u'.val < u.val ∧ adj u' v = true then (if a = 0 ∧ b = 1 then 2 else 0)
         else (if a ≠ b then 1 else 0)) else 0 := by
  unfold compPay
  rw [dif_pos (by simp), dif_pos (by simp)]
  have e : ∀ w : Fin n0, (⟨(Fin.castAdd n0 w).val, by simp⟩ : Fin n0) = w := fun w => Fin.ext (by simp)
  simp only [e, Fin.coe_castAdd]

lemma compPay_cn (v w : Fin n0) (a b : Fin 2) :
    compPay n0 adj (Fin.castAdd n0 v) (Fin.natAdd n0 w) a b =
      if w = v ∧ ∀ u' : Fin n0, adj u' v = false then
        (if a = 0 ∧ b = 0 then 1 else if a = 1 ∧ b = 1 then 2 else 0) else 0 := by
  unfold compPay
  rw [dif_pos (by simp), dif_neg (by simp)]
  have e : (⟨(Fin.castAdd n0 v).val, by simp⟩ : Fin n0) = v := Fin.ext (by simp)
  simp only [e, Fin.coe_natAdd, Fin.coe_castAdd, add_right_inj, Fin.val_inj]

lemma compPay_n (h : Fin n0) (u : Fin (n0 + n0)) (a b : Fin 2) :
    compPay n0 adj (Fin.natAdd n0 h) u a b =
      if u = Fin.natAdd n0 h then (if a ≠ b then 1 else 0) else 0 := by
  unfold compPay
  rw [dif_neg (by simp)]


lemma zero_of_gap {ι : Type*} [Fintype ι] [DecidableEq ι] {δ : ℝ}
    {G : ι → ι → Fin 2 → Fin 2 → ℝ} {σ : ι → Fin 2 → ℝ}
    (h : IsPolyWSNE δ G σ) (i : ι) (a a' : Fin 2)
    (hgap : polyUtil G σ i a + δ < polyUtil G σ i a') : σ i a = 0 := by
  rcases ((h.1 i).1 a).lt_or_eq with hp | hp
  · exact absurd (h.2 i a hp a') (by linarith)
  · exact hp.symm

lemma simp01 {ι : Type*} [Fintype ι] [DecidableEq ι] {δ : ℝ}
    {G : ι → ι → Fin 2 → Fin 2 → ℝ} {σ : ι → Fin 2 → ℝ}
    (h : IsPolyWSNE δ G σ) (i : ι) : σ i 0 = 1 - σ i 1 := by
  have := (h.1 i).2
  simp only [Fin.sum_univ_two] at this
  linarith

variable {adj} {σ : Fin (n0 + n0) ⊕ Fin (n0 + n0) → Fin 2 → ℝ} {δ : ℝ}

lemma val_copy0 (hδ : δ < 1) (hσ : IsPolyWSNE δ (thrPoly n0 adj) σ) (u : Fin (n0 + n0))
    (h : σ (Sum.inl u) 1 = 0) : σ (Sum.inr u) 1 = 0 :=
  zero_of_gap hσ (Sum.inr u) 1 0 (by
    rw [polyUtil_inr, polyUtil_inr, h, simp01 hσ, h]; linarith)

lemma val_copy1 (hδ : δ < 1) (hσ : IsPolyWSNE δ (thrPoly n0 adj) σ) (u : Fin (n0 + n0))
    (h : σ (Sum.inl u) 0 = 0) : σ (Sum.inr u) 1 = 1 := by
  have h1 : σ (Sum.inl u) 1 = 1 := by have := simp01 hσ (Sum.inl u); linarith
  have := zero_of_gap hσ (Sum.inr u) 0 1 (by rw [polyUtil_inr, polyUtil_inr, h, h1]; linarith)
  have := simp01 hσ (Sum.inr u); linarith

lemma helper_util (h : Fin n0) :
    polyUtil (thrPoly n0 adj) σ (Sum.inl (Fin.natAdd n0 h)) 0 = σ (Sum.inr (Fin.natAdd n0 h)) 1 ∧
    polyUtil (thrPoly n0 adj) σ (Sum.inl (Fin.natAdd n0 h)) 1 = σ (Sum.inr (Fin.natAdd n0 h)) 0 := by
  rw [polyUtil_inl, polyUtil_inl]
  simp only [compPay_n, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [Fin.sum_univ_two]

lemma helper_low (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hσ : IsPolyWSNE δ (thrPoly n0 adj) σ) (h : Fin n0) :
    1 / 2 - δ / 2 ≤ σ (Sum.inr (Fin.natAdd n0 h)) 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨e0, e1⟩ := helper_util (adj := adj) (σ := σ) h
  have z : σ (Sum.inl (Fin.natAdd n0 h)) 0 = 0 :=
    zero_of_gap hσ _ 0 1 (by rw [e0, e1, simp01 hσ (Sum.inr _)]; linarith)
  have := val_copy1 hδ hσ _ z
  linarith

lemma source_util (v : Fin n0) (hs : ∀ u, adj u v = false) :
    polyUtil (thrPoly n0 adj) σ (Sum.inl (Fin.castAdd n0 v)) 0 = σ (Sum.inr (Fin.natAdd n0 v)) 0 ∧
    polyUtil (thrPoly n0 adj) σ (Sum.inl (Fin.castAdd n0 v)) 1 =
      2 * σ (Sum.inr (Fin.natAdd n0 v)) 1 := by
  rw [polyUtil_inl, polyUtil_inl, Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [compPay_cn, compPay_cc, hs, Bool.false_eq_true, if_false, zero_mul,
    Finset.sum_const_zero, zero_add, implies_true, and_true, ite_mul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x (x_1 : Fin 2) => _)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [Fin.sum_univ_two]

lemma first_sum (v : Fin n0) (hs : ∃ u, adj u v = true) :
    ∑ u ∈ Finset.univ.filter (fun u => adj u v = true),
      (if ∃ u' : Fin n0, u'.val < u.val ∧ adj u' v = true then (0 : ℝ) else 1) = 1 := by
  have hne : (Finset.univ.filter (fun u => adj u v = true)).Nonempty := by
    obtain ⟨u, hu⟩ := hs; exact ⟨u, by simp [hu]⟩
  set m := (Finset.univ.filter (fun u => adj u v = true)).min' hne with hm
  have hmem : m ∈ Finset.univ.filter (fun u => adj u v = true) := Finset.min'_mem _ _
  rw [Finset.sum_congr rfl (g := fun u => if u = m then (1 : ℝ) else 0)]
  · rw [Finset.sum_ite_eq']; simp [hmem]
  intro u hu
  have hu' : adj u v = true := by simpa using hu
  by_cases he : u = m
  · subst he
    rw [if_neg, if_pos rfl]
    rintro ⟨u', hlt, hadj⟩
    have := Finset.min'_le (Finset.univ.filter (fun u => adj u v = true)) u' (by simp [hadj])
    rw [← hm] at this
    exact absurd hlt (not_lt.mpr (Fin.le_def.mp this))
  · rw [if_pos, if_neg he]
    refine ⟨m, ?_, by simpa using hmem⟩
    have := Finset.min'_le (Finset.univ.filter (fun u => adj u v = true)) u hu
    rw [← hm] at this
    exact lt_of_le_of_ne (Fin.le_def.mp this) (fun h => he (Fin.ext h).symm)

lemma nonsrc_diff (hσ : IsPolyWSNE δ (thrPoly n0 adj) σ) (v : Fin n0) (hs : ∃ u, adj u v = true) :
    polyUtil (thrPoly n0 adj) σ (Sum.inl (Fin.castAdd n0 v)) 0 -
      polyUtil (thrPoly n0 adj) σ (Sum.inl (Fin.castAdd n0 v)) 1 =
      2 * ∑ u ∈ Finset.univ.filter (fun u => adj u v = true), σ (Sum.inr (Fin.castAdd n0 u)) 1 - 1 := by
  have hn : ∀ w a b, compPay n0 adj (Fin.castAdd n0 v) (Fin.natAdd n0 w) a b = 0 := by
    intro w a b
    rw [compPay_cn, if_neg]
    rintro ⟨_, h⟩
    obtain ⟨u, hu⟩ := hs
    simp [h u] at hu
  rw [polyUtil_inl, polyUtil_inl, Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [hn, zero_mul, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_sub_distrib]
  have key : ∀ u : Fin n0,
      (∑ b, compPay n0 adj (Fin.castAdd n0 v) (Fin.castAdd n0 u) 0 b * σ (Sum.inr (Fin.castAdd n0 u)) b) -
      (∑ b, compPay n0 adj (Fin.castAdd n0 v) (Fin.castAdd n0 u) 1 b * σ (Sum.inr (Fin.castAdd n0 u)) b) =
      if adj u v = true then 2 * σ (Sum.inr (Fin.castAdd n0 u)) 1 -
        (if ∃ u' : Fin n0, u'.val < u.val ∧ adj u' v = true then 0 else 1) else 0 := by
    intro u
    have e := simp01 hσ (Sum.inr (Fin.castAdd n0 u))
    simp only [compPay_cc, Fin.sum_univ_two]
    by_cases ha : adj u v = true <;>
      by_cases hf : ∃ u' < u, adj u' v = true <;>
      simp [ha, hf] <;> linarith
  rw [Finset.sum_congr rfl (fun u _ => key u), ← Finset.sum_filter, Finset.sum_sub_distrib,
    first_sum v hs, Finset.mul_sum]


/-- The bridge: a `δ`-WSNE of `thrPoly` gives a `κ`-threshold solution. -/
theorem thr_sol (κ : ℝ) (hκ : 0 ≤ κ) (h0 : 0 ≤ δ) (h1 : δ < 2 * κ) (h2 : δ < 1 / 5)
    (hσ : IsPolyWSNE δ (thrPoly n0 adj) σ) :
    HZTractability.IsThresholdSol κ ⟨n0, adj⟩ (fun v => σ (Sum.inr (Fin.castAdd n0 v)) 1) := by
  refine ⟨fun v => ⟨(hσ.1 _).1 1, by
    have := simp01 hσ (Sum.inr (Fin.castAdd n0 v)); have := (hσ.1 (Sum.inr (Fin.castAdd n0 v))).1 0
    linarith⟩, fun v => ?_⟩
  show ((1 / 2 + κ < ∑ u ∈ Finset.univ.filter (fun u => adj u v = true),
      σ (Sum.inr (Fin.castAdd n0 u)) 1) → σ (Sum.inr (Fin.castAdd n0 v)) 1 ≤ κ) ∧
    ((∑ u ∈ Finset.univ.filter (fun u => adj u v = true), σ (Sum.inr (Fin.castAdd n0 u)) 1 <
      1 / 2 - κ) → 1 - κ ≤ σ (Sum.inr (Fin.castAdd n0 v)) 1)
  by_cases hs : ∃ u, adj u v = true
  · have hd := nonsrc_diff hσ v hs
    constructor
    · intro hS
      have z : σ (Sum.inl (Fin.castAdd n0 v)) 1 = 0 := zero_of_gap hσ _ 1 0 (by linarith)
      rw [val_copy0 (by linarith) hσ _ z]
      exact hκ
    · intro hS
      have z : σ (Sum.inl (Fin.castAdd n0 v)) 0 = 0 := zero_of_gap hσ _ 0 1 (by linarith)
      rw [val_copy1 (by linarith) hσ _ z]
      linarith
  · have hs' : ∀ u, adj u v = false := by
      intro u; by_contra h; exact hs ⟨u, by simpa using h⟩
    obtain ⟨e0, e1⟩ := source_util (σ := σ) v hs'
    have hl := helper_low h0 (by linarith) hσ v
    have z : σ (Sum.inl (Fin.castAdd n0 v)) 0 = 0 :=
      zero_of_gap hσ _ 0 1 (by rw [e0, e1, simp01 hσ (Sum.inr (Fin.natAdd n0 v))]; linarith)
    have hv := val_copy1 (by linarith) hσ _ z
    have hS : (Finset.univ.filter (fun u => adj u v = true)) = ∅ := by
      ext u; simp [hs']
    rw [hS, Finset.sum_empty, hv]
    constructor
    · intro h; linarith
    · intro _; linarith


omit σ δ in
lemma compPay_vals (v u : Fin (n0 + n0)) (a b : Fin 2) :
    compPay n0 adj v u a b = 0 ∨ compPay n0 adj v u a b = 1 ∨ compPay n0 adj v u a b = 2 := by
  unfold compPay; split_ifs <;> norm_num

omit σ δ in
lemma compPay_shape (v u : Fin (n0 + n0)) :
    (compPay n0 adj v u 0 1 = 0 ∧ compPay n0 adj v u 1 0 = 0) ∨
      (compPay n0 adj v u 0 0 = 0 ∧ compPay n0 adj v u 1 1 = 0) := by
  unfold compPay
  split_ifs <;> first | (left; norm_num; done) | (right; norm_num; done) | (exfalso; norm_num at *)

omit σ δ in
lemma cc_ne (v u : Fin n0) (h : thrPoly n0 adj (Sum.inl (Fin.castAdd n0 v))
    (Sum.inr (Fin.castAdd n0 u)) ≠ 0) : adj u v = true := by
  by_contra hc
  apply h; funext a b
  simp only [thrPoly, compPay_cc, hc, Bool.false_eq_true, if_false]; rfl

omit σ δ in
lemma cn_ne (v w : Fin n0) (h : thrPoly n0 adj (Sum.inl (Fin.castAdd n0 v))
    (Sum.inr (Fin.natAdd n0 w)) ≠ 0) : w = v ∧ ∀ u', adj u' v = false := by
  by_contra hc
  apply h; funext a b
  simp only [thrPoly]; rw [compPay_cn, if_neg hc]; rfl

omit σ δ in
lemma n_ne (h : Fin n0) (u : Fin (n0 + n0)) (hne : thrPoly n0 adj (Sum.inl (Fin.natAdd n0 h))
    (Sum.inr u) ≠ 0) : u = Fin.natAdd n0 h := by
  by_contra hc
  apply hne; funext a b
  simp only [thrPoly, compPay_n, hc, if_false]; rfl

omit σ δ in
lemma r_ne (u : Fin (n0 + n0)) (v : Fin (n0 + n0))
    (hne : thrPoly n0 adj (Sum.inr u) (Sum.inl v) ≠ 0) : u = v := by
  by_contra hc
  apply hne; funext a b
  simp only [thrPoly, hc, if_false]; rfl

omit σ δ in
/-- The polymatrix game of a threshold graph with in- and out-degrees at most two is in the
restricted class, and is bipartite between comparators (left) and values (right). -/
theorem thr_restricted
    (hin : ∀ v, (Finset.univ.filter (fun u => adj u v = true)).card ≤ 2)
    (hout : ∀ u, (Finset.univ.filter (fun t => adj u t = true)).card ≤ 2) :
    IsRestricted (thrPoly n0 adj) ∧ (∀ i i', thrPoly n0 adj (Sum.inl i) (Sum.inl i') = 0) ∧
      (∀ j j', thrPoly n0 adj (Sum.inr j) (Sum.inr j') = 0) := by
  classical
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  · rintro (i | i) (j | j) _ a b
    · left; rfl
    · exact compPay_vals i j a b
    · simp only [thrPoly]; split_ifs <;> norm_num
    · left; rfl
  · rintro (i | i) (j | j) _
    · left; exact ⟨rfl, rfl⟩
    · exact compPay_shape i j
    · simp only [thrPoly]; left; split_ifs <;> simp_all
    · left; exact ⟨rfl, rfl⟩
  · refine ⟨Sum.isLeft, ?_⟩
    rintro (i | i) (j | j) _ h
    · exact absurd rfl h
    · simp
    · simp
    · exact absurd rfl h
  · rintro (i | i)
    · refine Fin.addCases (fun v => ?_) (fun h => ?_) i
      · by_cases hs : ∃ u, adj u v = true
        · refine le_trans (Finset.card_le_card (t := (Finset.univ.filter (fun u => adj u v = true)).image
            (fun u => (Sum.inr (Fin.castAdd n0 u) : Fin (n0 + n0) ⊕ Fin (n0 + n0)))) ?_)
            (le_trans Finset.card_image_le (hin v))
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rcases j with j | j
          · exact absurd rfl hj.2
          · revert hj
            refine Fin.addCases (fun u => ?_) (fun w => ?_) j
            · intro hj; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨u, cc_ne v u hj.2, rfl⟩
            · intro hj
              obtain ⟨_, h2⟩ := cn_ne v w hj.2
              obtain ⟨u, hu⟩ := hs
              simp [h2 u] at hu
        · refine le_trans (Finset.card_le_card (t := {Sum.inr (Fin.natAdd n0 v)}) ?_) (by simp)
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rcases j with j | j
          · exact absurd rfl hj.2
          · revert hj
            refine Fin.addCases (fun u => ?_) (fun w => ?_) j
            · intro hj; exact absurd ⟨u, cc_ne v u hj.2⟩ hs
            · intro hj; obtain ⟨h1, _⟩ := cn_ne v w hj.2; simp [h1]
      · refine le_trans (Finset.card_le_card (t := {Sum.inr (Fin.natAdd n0 h)}) ?_) (by simp)
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rcases j with j | j
        · exact absurd rfl hj.2
        · simp [n_ne h j hj.2]
    · refine le_trans (Finset.card_le_card (t := {Sum.inl i}) ?_) (by simp)
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rcases j with j | j
      · simp [r_ne i j hj.2]
      · exact absurd rfl hj.2
  · rintro (i | i)
    · refine le_trans (Finset.card_le_card (t := {Sum.inr i}) ?_) (by simp)
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rcases j with j | j
      · exact absurd rfl hj.2
      · simp [r_ne j i hj.2]
    · refine Fin.addCases (fun u => ?_) (fun w => ?_) i
      · refine le_trans (Finset.card_le_card (t := (Finset.univ.filter (fun t => adj u t = true)).image
            (fun v => (Sum.inl (Fin.castAdd n0 v) : Fin (n0 + n0) ⊕ Fin (n0 + n0)))) ?_)
            (le_trans Finset.card_image_le (hout u))
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rcases j with j | j
        · revert hj
          refine Fin.addCases (fun v => ?_) (fun h => ?_) j
          · intro hj; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨v, cc_ne v u hj.2, rfl⟩
          · intro hj
            have := n_ne h _ hj.2
            exact absurd (congrArg Fin.val this) (by simp; omega)
        · exact absurd rfl hj.2
      · refine le_trans (Finset.card_le_card
            (t := {Sum.inl (Fin.castAdd n0 w), Sum.inl (Fin.natAdd n0 w)}) ?_) (Finset.card_le_two)
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rcases j with j | j
        · revert hj
          refine Fin.addCases (fun v => ?_) (fun h => ?_) j
          · intro hj; obtain ⟨h1, _⟩ := cn_ne v w hj.2; simp [h1]
          · intro hj
            have := n_ne h _ hj.2
            have e : w = h := Fin.ext (by have := congrArg Fin.val this; simp at this; omega)
            simp [e]
        · exact absurd rfl hj.2

end analysis
end SparseWinLose.BridgePf

open SparseWinLose SparseWinLose.Bridge in
theorem solution (n0 : ℕ) (adj : Fin n0 → Fin n0 → Bool)
    (hin : ∀ v, (Finset.univ.filter (fun u => adj u v = true)).card ≤ 2)
    (hout : ∀ u, (Finset.univ.filter (fun t => adj u t = true)).card ≤ 2) :
    IsRestricted (thrPoly n0 adj) ∧ (∀ i i', thrPoly n0 adj (Sum.inl i) (Sum.inl i') = 0) ∧
      (∀ j j', thrPoly n0 adj (Sum.inr j) (Sum.inr j') = 0) :=
  SparseWinLose.BridgePf.thr_restricted hin hout
