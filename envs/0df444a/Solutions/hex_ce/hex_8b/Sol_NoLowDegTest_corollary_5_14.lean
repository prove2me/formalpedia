-- Prove2me | solution 1 for NoLowDegTest.corollary_5_14
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:50:08.280295+00:00
-- url     : https://prove2.me/submissions/2445b16d-9350-4f92-8594-17fbbb90756f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Theorems.hex_4d.hex_8c.Thm_NoLowDegTest_theorem_5_4
import Theorems.hex_17.hex_47.Thm_NoLowDegTest_corollary_5_13
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller
import Definitions.hex_52.hex_74.Def_TwoFoldOPI_Supplement_rmCount

set_option autoImplicit false

open Matrix ComplexOrder

open NoLowDegTest

namespace C514

/-- The coordinate map of a functional on `P_{m,d,q}` in the monomial spanning family. -/
noncomputable def coordMap (m q : ℕ) (d : ℤ) :
    Module.Dual (ZMod q) (polySpace m q d) →ₗ[ZMod q] (Monos m q d → ZMod q) where
  toFun φ := fun α => φ ⟨monomial α.1, Submodule.subset_span ⟨α, rfl⟩⟩
  map_add' φ ψ := by funext α; simp
  map_smul' c φ := by funext α; simp

lemma coordMap_evalE (m q : ℕ) (d : ℤ) (u : Fin m → ZMod q) :
    coordMap m q d (evalE m q d u) = column m q d u := by
  funext α; rfl

lemma coordMap_ker (m q : ℕ) (d : ℤ) : LinearMap.ker (coordMap m q d) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro φ hφ
  ext ⟨f, hf⟩
  simp only [LinearMap.zero_apply]
  have hspan : ∀ g (hg : g ∈ polySpace m q d), φ ⟨g, hg⟩ = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨α, rfl⟩ := hx
      exact congrFun hφ α
    | zero => exact (map_zero φ : φ 0 = 0) ▸ rfl
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, Submodule.add_mem _ hx hy⟩ : polySpace m q d) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this, map_add, ihx, ihy, add_zero]
    | smul c x hx ih =>
      have : (⟨c • x, Submodule.smul_mem _ c hx⟩ : polySpace m q d) = c • ⟨x, hx⟩ := rfl
      rw [this, map_smul, ih, smul_zero]
  exact hspan f hf


lemma errVec_apply {m q : ℕ} [hq : Fact q.Prime] {t : ℕ} (a : Fin t → (Fin m → ZMod q))
    (ha : Function.Injective a) (x : Fin m → ZMod q) :
    (errVec a : (Fin m → ZMod q) → ZMod q) x = if x ∈ Finset.univ.image a then 1 else 0 := by
  unfold errVec
  rw [Finset.sum_apply]
  simp only [Pi.single_apply]
  by_cases hx : x ∈ Finset.univ.image a
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    rw [if_pos hx]
    have : ∀ i, (a j = a i) ↔ (j = i) := fun i => ⟨fun h => ha h, fun h => h ▸ rfl⟩
    simp only [this]
    rw [Finset.sum_ite_eq]; simp
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    intro h; apply hx; rw [h]; exact Finset.mem_image_of_mem a (Finset.mem_univ i)

lemma wt_errVec {m q : ℕ} [hq : Fact q.Prime] {t : ℕ} (a : Fin t → (Fin m → ZMod q))
    (ha : Function.Injective a) : wt (errVec a : (Fin m → ZMod q) → ZMod q) = t := by
  unfold wt
  have : (Finset.univ.filter fun x => (errVec a : (Fin m → ZMod q) → ZMod q) x ≠ 0) =
      Finset.univ.image a := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, errVec_apply a ha]
    by_cases hx : x ∈ Finset.univ.image a
    · simp only [hx, if_true, ne_eq, one_ne_zero, not_false_eq_true]
    · simp only [hx, if_false, ne_eq, not_true_eq_false]
  rw [this, Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]

lemma good_sub {m q : ℕ} [hq : Fact q.Prime] (d t : ℕ) (a : Fin t → (Fin m → ZMod q))
    (h : LinearIndependent (ZMod q) (fun i => evalE m q d (a i))) :
    ∀ e' : (Fin m → ZMod q) → ZMod q, wt e' ≤ t →
      e' - (errVec a : (Fin m → ZMod q) → ZMod q) ∈
        RM q m ((m : ℤ) * ((q : ℤ) - 1) - (2 * (d : ℤ) + 2)) → e' = errVec a := by
  have hinj : Function.Injective a := fun i j hij => h.injective (by simp only [hij])
  set U := Finset.univ.image a with hUdef
  have hU : LinearIndependent (ZMod q) (fun u : U => column m q d (u : Fin m → ZMod q)) := by
    have h2 : LinearIndependent (ZMod q) (fun i => column m q d (a i)) := by
      have := h.map' (coordMap m q d) (coordMap_ker m q d)
      simpa [Function.comp_def, coordMap_evalE] using this
    let e : Fin t ≃ U := Equiv.ofBijective
      (fun i => ⟨a i, Finset.mem_image_of_mem a (Finset.mem_univ i)⟩)
      ⟨fun i j hij => hinj (congrArg Subtype.val hij), fun ⟨u, hu⟩ => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu; exact ⟨i, rfl⟩⟩
    exact (linearIndependent_equiv e).1 h2
  intro e' hwt hmem
  by_contra hne
  have hsupp : ∀ x, x ∉ U → (errVec a : (Fin m → ZMod q) → ZMod q) x = 0 := by
    intro x hx; rw [errVec_apply a hinj, if_neg hx]
  have := corollary_5_13 d U hU (errVec a) hsupp e' hmem hne
  rw [wt_errVec a hinj] at this
  omega

end C514

open Classical in
/-- Corollary 5.14, arXiv:2608.00265v1, p. 30: let `q` be prime, `m ≥ 1`,
`0 ≤ d ≤ ⌊(m(q−1)−2)/2⌋`, `0 ≤ r ≤ m`, `t ≤ D_{d,q}(r)` and `e_t ∼ E^t_{q^m,q}`. With `H` a
parity-check matrix of `RM_q[m, m(q−1) − (2d+2)]`, with probability at least `1 − tq^{r−m}` the error
pattern `e_t` is the unique error pattern of weight at most `t` having syndrome `He_t` (same syndrome
= same coset of the code). -/
theorem solution {m q : ℕ} [Fact q.Prime] (hm : 1 ≤ m) (d r t : ℕ)
    (hd : 2 * d + 2 ≤ m * (q - 1)) (hr : r ≤ m) (ht : t ≤ TwoFoldOPI.Supplement.rmCount q r d) :
    1 - (t : ℝ) * (q : ℝ) ^ ((r : ℤ) - m) ≤
      ((Finset.univ.filter fun a : Fin t → (Fin m → ZMod q) =>
          ∀ e' : (Fin m → ZMod q) → ZMod q, wt e' ≤ t →
            e' - (errVec a : (Fin m → ZMod q) → ZMod q) ∈
              RM q m ((m : ℤ) * ((q : ℤ) - 1) - (2 * (d : ℤ) + 2)) →
            e' = errVec a).card : ℝ) / (q : ℝ) ^ (m * t) := by
  have h54 := theorem_5_4 hm d r t (by omega) hr ht
  refine le_trans h54 ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun a ha => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact C514.good_sub d t a ha)
