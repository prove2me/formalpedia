-- Prove2me | solution 1 for AgainstProb.lemma_C_13
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:16:27.684397+00:00
-- url     : https://prove2.me/submissions/3b6ff88f-8ab2-415d-9257-9fb83b244d5c

import Mathlib
import Definitions.hex_e4.hex_68.Def_AgainstProb_KeyLock

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open QAlgorithms.Papers.Independent.Next46.P02 Filter Topology
open scoped ENNReal InnerProductSpace TensorProduct

open AgainstProb
open MeasureTheory

namespace C13Aux

/-- All bit strings of length `n`. -/
def strs : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (strs n).map ⟨List.cons false, List.cons_injective⟩ ∪
      (strs n).map ⟨List.cons true, List.cons_injective⟩

lemma mem_strs : ∀ n (s : List Bool), s ∈ strs n ↔ s.length = n := by
  intro n
  induction n with
  | zero => intro s; simp [strs, List.length_eq_zero_iff]
  | succ n ih =>
    intro s
    simp only [strs, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> simp [(ih t).1 ht]
    · intro hs
      match s, hs with
      | b :: t, hs =>
        have ht : t.length = n := by simpa using hs
        cases b
        · left; exact ⟨t, (ih t).2 ht, rfl⟩
        · right; exact ⟨t, (ih t).2 ht, rfl⟩

lemma strs_disj (n : ℕ) : Disjoint ((strs n).map ⟨List.cons false, List.cons_injective⟩)
    ((strs n).map ⟨List.cons true, List.cons_injective⟩) := by
  rw [Finset.disjoint_left]
  intro s h1 h2
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
  obtain ⟨t, _, rfl⟩ := h1
  obtain ⟨t', _, h⟩ := h2
  simp at h

lemma integral_split (f : ℝ → ℝ) (hf : Integrable f unitMeasure) (a b c : ℝ) (hab : a ≤ b)
    (hbc : b ≤ c) :
    ∫ x in Set.Icc a c, f x ∂unitMeasure =
      ∫ x in Set.Icc a b, f x ∂unitMeasure + ∫ x in Set.Icc b c, f x ∂unitMeasure := by
  rw [← Set.Icc_union_Icc_eq_Icc hab hbc]
  apply integral_union_ae
  · rw [AEDisjoint]
    have hsub : Set.Icc a b ∩ Set.Icc b c ⊆ {b} := by
      intro x hx; simp only [Set.mem_inter_iff, Set.mem_Icc] at hx
      simp only [Set.mem_singleton_iff]; linarith [hx.1.2, hx.2.1]
    refine measure_mono_null hsub ?_
    rw [Measure.restrict_apply' measurableSet_Icc]
    exact measure_mono_null Set.inter_subset_left (Real.volume_singleton)
  · exact measurableSet_Icc.nullMeasurableSet
  · exact hf.integrableOn
  · exact hf.integrableOn

lemma dyadic_split (f : ℝ → ℝ) (hf : Integrable f unitMeasure) : ∀ (n : ℕ) (a ℓ : ℝ), 0 ≤ ℓ →
    ∫ x in Set.Icc a (a + ℓ), f x ∂unitMeasure =
      ∑ s ∈ strs n, ∫ x in Set.Icc (a + ℓ * dyLeft s) (a + ℓ * dyLeft s + ℓ * (1 / 2 : ℝ) ^ n),
        f x ∂unitMeasure := by
  intro n
  induction n with
  | zero => intro a ℓ _; simp [strs, dyLeft]
  | succ n ih =>
    intro a ℓ hℓ
    rw [integral_split f hf a (a + ℓ / 2) (a + ℓ) (by linarith) (by linarith)]
    rw [show a + ℓ = (a + ℓ / 2) + ℓ / 2 by ring]
    rw [show a + ℓ / 2 = a + ℓ / 2 from rfl]
    rw [ih a (ℓ / 2) (by linarith), ih (a + ℓ / 2) (ℓ / 2) (by linarith)]
    rw [strs, Finset.sum_union (strs_disj n), Finset.sum_map, Finset.sum_map]
    congr 1
    · refine Finset.sum_congr rfl (fun s _ => ?_)
      simp only [Function.Embedding.coeFn_mk, dyLeft, Bool.false_eq_true, ↓reduceIte]
      congr 2 <;> ring
    · refine Finset.sum_congr rfl (fun s _ => ?_)
      simp only [Function.Embedding.coeFn_mk, dyLeft, ↓reduceIte]
      congr 2 <;> ring

lemma keyUnit_eq_sum (n : ℕ) : keyUnit = ∑ s ∈ strs n, keyEff s := by
  apply LinearMap.ext
  intro f
  rw [LinearMap.sum_apply]
  have h := dyadic_split (f : ℝ → ℝ) (L1.integrable_coeFn f) n 0 1 zero_le_one
  simp only [zero_add, one_mul] at h
  show ∫ x in Set.Icc 0 1, (f : ℝ → ℝ) x ∂unitMeasure = _
  rw [h]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  have hl := (mem_strs n s).1 hs
  show _ = ∫ x in dyI s, (f : ℝ → ℝ) x ∂unitMeasure
  rw [dyI, hl]

/-- The affine involution `e ↦ u − e`. -/
def complAff {V : Type} [AddCommGroup V] [Module ℝ V] (u : V) : V →ᵃ[ℝ] V where
  toFun e := u - e
  linear := -LinearMap.id
  map_vadd' p v := by simp only [vadd_eq_add, LinearMap.neg_apply, LinearMap.id_coe, id_eq]; abel

lemma compl_mem_convexHull {V : Type} [AddCommGroup V] [Module ℝ V] (u : V) (G : Set V)
    (hG : ∀ g ∈ G, u - g ∈ G) (e : V) (he : e ∈ convexHull ℝ G) : u - e ∈ convexHull ℝ G := by
  have h1 : complAff u e ∈ (complAff u) '' convexHull ℝ G := Set.mem_image_of_mem _ he
  rw [AffineMap.image_convexHull] at h1
  refine convexHull_mono ?_ h1
  rintro _ ⟨g, hg, rfl⟩
  exact hG g hg

lemma keyE_compl (e : Module.Dual ℝ L1I) (he : e ∈ keySystem.E) : keyUnit - e ∈ keySystem.E := by
  apply compl_mem_convexHull keyUnit _ _ e he
  rintro g ⟨n, R, hR, rfl⟩
  refine ⟨n, strs n \ R, fun s hs => (mem_strs n s).1 (Finset.mem_sdiff.1 hs).1, ?_⟩
  have hsub : R ⊆ strs n := fun s hs => (mem_strs n s).2 (hR s hs)
  rw [keyUnit_eq_sum n, ← Finset.sum_sdiff hsub, add_sub_cancel_right]

lemma lockE_compl (e : Module.Dual ℝ (L1I × ℝ)) (he : e ∈ lockSystem.E) :
    lockUnit - e ∈ lockSystem.E := by
  apply compl_mem_convexHull lockUnit _ _ e he
  rintro g (⟨s, rfl⟩ | ⟨s, rfl⟩)
  · exact Or.inr ⟨s, rfl⟩
  · left; exact ⟨s, by simp [lockClosed]⟩

section tensor
variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

lemma dualTensor_tmul (a : Module.Dual ℝ V) (b : Module.Dual ℝ W) (x : V) (y : W) :
    dualTensor a b (x ⊗ₜ y) = a x * b y := by
  simp [dualTensor]

lemma dualTensor_sum_sum {p q : ℕ} (fa : Fin p → Module.Dual ℝ V) (fb : Fin q → Module.Dual ℝ W) :
    ∑ i, ∑ j, dualTensor (fa i) (fb j) = dualTensor (∑ i, fa i) (∑ j, fb j) := by
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.sum_apply, dualTensor_tmul, Finset.sum_mul_sum]

end tensor

/-! ### Distances -/

lemma sum_le_dist (A : GPTData) (M : Set (GPTFam A.V)) (f : GPTFam A.V) (hf : f ∈ M) (ω₁ ω₂ : A.S) :
    ∑ j, ENNReal.ofReal |f.e j ω₁.1 - f.e j ω₂.1| ≤ 2 * A.dist M ω₁ ω₂ := by
  unfold GPTData.dist
  set X := ⨆ g ∈ M, ∑ i, ENNReal.ofReal |g.e i ω₁.1 - g.e i ω₂.1| with hX
  have h1 : ∑ j, ENNReal.ofReal |f.e j ω₁.1 - f.e j ω₂.1| ≤ X := by
    rw [hX]; exact le_iSup₂_of_le f hf le_rfl
  have h2 : (2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * X) = X := by
    rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rw [h2]; exact h1

lemma dist_triangle (A : GPTData) (M : Set (GPTFam A.V)) (x y z : A.S) :
    A.dist M x z ≤ A.dist M x y + A.dist M y z := by
  unfold GPTData.dist
  rw [← mul_add]
  gcongr
  apply iSup₂_le
  intro f hf
  calc ∑ i, ENNReal.ofReal |f.e i x.1 - f.e i z.1|
      ≤ ∑ i, (ENNReal.ofReal |f.e i x.1 - f.e i y.1| + ENNReal.ofReal |f.e i y.1 - f.e i z.1|) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    _ = ∑ i, ENNReal.ofReal |f.e i x.1 - f.e i y.1| + ∑ i, ENNReal.ofReal |f.e i y.1 - f.e i z.1| :=
        Finset.sum_add_distrib
    _ ≤ (⨆ g ∈ M, ∑ i, ENNReal.ofReal |g.e i x.1 - g.e i y.1|) +
          ⨆ g ∈ M, ∑ i, ENNReal.ofReal |g.e i y.1 - g.e i z.1| :=
        add_le_add (le_iSup₂_of_le f hf le_rfl) (le_iSup₂_of_le f hf le_rfl)

lemma dist_self (A : GPTData) (M : Set (GPTFam A.V)) (x : A.S) : A.dist M x x = 0 := by
  unfold GPTData.dist
  simp

/-- Two distances with `d ≤ d' ≤ C d` generate the same topology. -/
lemma topOf_eq {X : Type} (d d' : X → X → ℝ≥0∞) (C : ℝ≥0∞) (hC : C ≠ ⊤) (hC0 : C ≠ 0)
    (h1 : ∀ x y, d x y ≤ d' x y) (h2 : ∀ x y, d' x y ≤ C * d x y)
    (ht : ∀ x y z, d x z ≤ d x y + d y z) (ht' : ∀ x y z, d' x z ≤ d' x y + d' y z)
    (hs : ∀ x, d x x = 0) (hs' : ∀ x, d' x x = 0) : topOf d = topOf d' := by
  apply le_antisymm
  · -- every `d'`-ball is open for `topOf d`
    apply le_generateFrom
    rintro U ⟨x, r, hr, rfl⟩
    have : {y | d' x y < r} = ⋃ y ∈ {y | d' x y < r}, {z | d y z < (r - d' x y) / C} := by
      ext z; constructor
      · intro hz
        refine Set.mem_iUnion₂.2 ⟨z, hz, ?_⟩
        simp only [Set.mem_ofPred_eq, hs]
        exact ENNReal.div_pos (ne_of_gt (tsub_pos_of_lt hz)) hC
      · intro hz
        obtain ⟨y, hy, hyz⟩ := Set.mem_iUnion₂.1 hz
        simp only [Set.mem_ofPred_eq] at hy hyz ⊢
        have hlt : d' y z < r - d' x y := by
          calc d' y z ≤ C * d y z := h2 y z
            _ = d y z * C := mul_comm _ _
            _ < ((r - d' x y) / C) * C := ENNReal.mul_lt_mul_left hC0 hC hyz
            _ = r - d' x y := ENNReal.div_mul_cancel hC0 hC
        calc d' x z ≤ d' x y + d' y z := ht' x y z
          _ < d' x y + (r - d' x y) := ENNReal.add_lt_add_left (ne_top_of_lt hy) hlt
          _ = r := add_tsub_cancel_of_le hy.le
    rw [this]
    refine @isOpen_biUnion X X (topOf d) _ _ (fun y hy => ?_)
    apply TopologicalSpace.isOpen_generateFrom_of_mem
    exact ⟨y, (r - d' x y) / C, ENNReal.div_pos (ne_of_gt (tsub_pos_of_lt hy)) hC, rfl⟩
  · apply le_generateFrom
    rintro U ⟨x, r, hr, rfl⟩
    have : {y | d x y < r} = ⋃ y ∈ {y | d x y < r}, {z | d' y z < r - d x y} := by
      ext z; constructor
      · intro hz
        refine Set.mem_iUnion₂.2 ⟨z, hz, ?_⟩
        simp only [Set.mem_ofPred_eq, hs']
        exact tsub_pos_of_lt hz
      · intro hz
        obtain ⟨y, hy, hyz⟩ := Set.mem_iUnion₂.1 hz
        simp only [Set.mem_ofPred_eq] at hy hyz ⊢
        calc d x z ≤ d x y + d y z := ht x y z
          _ ≤ d x y + d' y z := add_le_add le_rfl (h1 y z)
          _ < d x y + (r - d x y) := ENNReal.add_lt_add_left (ne_top_of_lt hy) hyz
          _ = r := add_tsub_cancel_of_le hy.le
    rw [this]
    refine @isOpen_biUnion X X (topOf d') _ _ (fun y hy => ?_)
    apply TopologicalSpace.isOpen_generateFrom_of_mem
    exact ⟨y, r - d x y, tsub_pos_of_lt hy, rfl⟩

/-! ### The key-lock system -/

lemma keyUnit_mem : keyUnit ∈ keySystem.E :=
  subset_convexHull ℝ _ ⟨0, strs 0, fun s hs => (mem_strs 0 s).1 hs, keyUnit_eq_sum 0⟩

lemma lockOpen_mem : lockOpen [] ∈ lockSystem.E :=
  subset_convexHull ℝ _ (Or.inl ⟨[], rfl⟩)

lemma twoK_meas (e : Module.Dual ℝ keySystem.V) (he : e ∈ keySystem.E) :
    keySystem.twoOutcome e ∈ keySystem.meas := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · exact he
    · exact keyE_compl e he
  · show ∑ i : Fin 2, ![e, keySystem.unit - e] i = keySystem.unit
    rw [Fin.sum_univ_two]; simp

lemma twoL_meas (e : Module.Dual ℝ lockSystem.V) (he : e ∈ lockSystem.E) :
    lockSystem.twoOutcome e ∈ lockSystem.meas := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · exact he
    · exact lockE_compl e he
  · show ∑ i : Fin 2, ![e, lockSystem.unit - e] i = lockSystem.unit
    rw [Fin.sum_univ_two]; simp

lemma prod_mem (eK : Module.Dual ℝ keyLock.A.V) (heK : eK ∈ keyLock.A.E)
    (eL : Module.Dual ℝ keyLock.B.V) (heL : eL ∈ keyLock.B.E) :
    keyLock.prodFam (keyLock.A.twoOutcome eK) (keyLock.B.twoOutcome eL) ∈ keyLock.localMeas :=
  ⟨_, twoK_meas eK heK, _, twoL_meas eL heL, rfl⟩

lemma prod_sum (eK : Module.Dual ℝ keyLock.A.V) (eL : Module.Dual ℝ keyLock.B.V) :
    ∑ k, (keyLock.prodFam (keyLock.A.twoOutcome eK) (keyLock.B.twoOutcome eL)).e k =
      keyLock.AB.unit := by
  set g : Fin 2 × Fin 2 → Module.Dual ℝ keyLock.AB.V := fun p =>
    keyLock.peff ((keyLock.A.twoOutcome eK).e p.1) ((keyLock.B.twoOutcome eL).e p.2) with hg
  have hsK : ∑ i : Fin 2, ![eK, keyLock.A.unit - eK] i = keyLock.A.unit := by
    rw [Fin.sum_univ_two]; simp
  have hsL : ∑ i : Fin 2, ![eL, keyLock.B.unit - eL] i = keyLock.B.unit := by
    rw [Fin.sum_univ_two]; simp
  have h3 : (∑ i : Fin 2, ∑ j : Fin 2, g (i, j)) =
      dualTensor (∑ i : Fin 2, ![eK, keyLock.A.unit - eK] i)
        (∑ j : Fin 2, ![eL, keyLock.B.unit - eL] j) := dualTensor_sum_sum _ _
  rw [hsK, hsL] at h3
  calc ∑ k, (keyLock.prodFam (keyLock.A.twoOutcome eK) (keyLock.B.twoOutcome eL)).e k
      = ∑ k : Fin (2 * 2), g (finProdFinEquiv.symm k) := rfl
    _ = ∑ p, g p := Equiv.sum_comp finProdFinEquiv.symm g
    _ = ∑ i, ∑ j, g (i, j) := Fintype.sum_prod_type g
    _ = keyLock.AB.unit := h3

lemma prod_entry (eK : Module.Dual ℝ keyLock.A.V) (eL : Module.Dual ℝ keyLock.B.V) :
    (keyLock.prodFam (keyLock.A.twoOutcome eK) (keyLock.B.twoOutcome eL)).e
      (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) = keyLock.peff eK eL := by
  simp only [GPTBipartite.prodFam, Equiv.symm_apply_apply]
  rfl

/-- The distance `d_{M⊗}` on the key-lock state space. -/
noncomputable abbrev D0 : keyLock.AB.S → keyLock.AB.S → ℝ≥0∞ := keyLock.AB.dist keyLock.localMeas

lemma prod_bound (eK : Module.Dual ℝ keyLock.A.V) (heK : eK ∈ keyLock.A.E)
    (eL : Module.Dual ℝ keyLock.B.V) (heL : eL ∈ keyLock.B.E) (ω₁ ω₂ : keyLock.AB.S) :
    ENNReal.ofReal |keyLock.peff eK eL ω₁.1 - keyLock.peff eK eL ω₂.1| ≤ 2 * D0 ω₁ ω₂ := by
  have h := sum_le_dist keyLock.AB keyLock.localMeas _ (prod_mem eK heK eL heL) ω₁ ω₂
  refine le_trans ?_ h
  set f := keyLock.prodFam (keyLock.A.twoOutcome eK) (keyLock.B.twoOutcome eL) with hf
  calc ENNReal.ofReal |keyLock.peff eK eL ω₁.1 - keyLock.peff eK eL ω₂.1|
      = ENNReal.ofReal |f.e (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) ω₁.1 -
          f.e (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) ω₂.1| := by
        have he : f.e (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) = keyLock.peff eK eL :=
          prod_entry eK eL
        rw [he]
    _ ≤ ∑ j, ENNReal.ofReal |f.e j ω₁.1 - f.e j ω₂.1| :=
        Finset.single_le_sum (f := fun j => ENNReal.ofReal |f.e j ω₁.1 - f.e j ω₂.1|)
          (fun j _ => zero_le) (Finset.mem_univ _)

lemma unit_bound (ω₁ ω₂ : keyLock.AB.S) :
    ENNReal.ofReal |keyLock.AB.unit ω₁.1 - keyLock.AB.unit ω₂.1| ≤ 2 * D0 ω₁ ω₂ := by
  have h := sum_le_dist keyLock.AB keyLock.localMeas _
    (prod_mem keyUnit keyUnit_mem (lockOpen []) lockOpen_mem) ω₁ ω₂
  refine le_trans ?_ h
  set f := keyLock.prodFam (keyLock.A.twoOutcome keyUnit) (keyLock.B.twoOutcome (lockOpen [])) with hf
  have hs := prod_sum keyUnit (lockOpen [])
  rw [← hf] at hs
  have h1 : keyLock.AB.unit ω₁.1 - keyLock.AB.unit ω₂.1 = ∑ j, (f.e j ω₁.1 - f.e j ω₂.1) := by
    rw [← hs, LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_sub_distrib]
  rw [h1, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)

lemma E_bound (E : Module.Dual ℝ (L1I ⊗[ℝ] (L1I × ℝ))) (hE : E ∈ keyLockSystem.E) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ ω₁ ω₂ : keyLock.AB.S,
      ENNReal.ofReal |E ω₁.1 - E ω₂.1| ≤ K * D0 ω₁ ω₂ := by
  obtain ⟨_, n, p, eK, eL, hmem, hform⟩ := hE
  set P : ℝ≥0∞ := ∑ i, ENNReal.ofReal (p i) with hP
  have hPt : P ≠ ⊤ := by
    rw [hP]; exact ENNReal.sum_ne_top.2 (fun i _ => ENNReal.ofReal_ne_top)
  set S : Module.Dual ℝ (L1I ⊗[ℝ] (L1I × ℝ)) := ∑ i, p i • dualTensor (eK i) (eL i) with hSdef
  have hSω : ∀ ω : L1I ⊗[ℝ] (L1I × ℝ), S ω = ∑ i, p i * dualTensor (eK i) (eL i) ω := by
    intro ω; rw [hSdef, LinearMap.sum_apply]; rfl
  have hS : ∀ ω₁ ω₂ : keyLock.AB.S, ENNReal.ofReal |S ω₁.1 - S ω₂.1| ≤ P * (2 * D0 ω₁ ω₂) := by
    intro ω₁ ω₂
    rw [hSω ω₁.1, hSω ω₂.1, ← Finset.sum_sub_distrib]
    calc ENNReal.ofReal |∑ i, (p i * dualTensor (eK i) (eL i) ω₁.1 - p i * dualTensor (eK i) (eL i) ω₂.1)|
        ≤ ENNReal.ofReal (∑ i, p i * |dualTensor (eK i) (eL i) ω₁.1 - dualTensor (eK i) (eL i) ω₂.1|) := by
          apply ENNReal.ofReal_le_ofReal
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg (hmem i).1]
      _ = ∑ i, ENNReal.ofReal (p i) *
            ENNReal.ofReal |dualTensor (eK i) (eL i) ω₁.1 - dualTensor (eK i) (eL i) ω₂.1| := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hmem i).1 (abs_nonneg _))]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [ENNReal.ofReal_mul (hmem i).1]
      _ ≤ ∑ i, ENNReal.ofReal (p i) * (2 * D0 ω₁ ω₂) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          gcongr
          exact prod_bound (eK i) (hmem i).2.1 (eL i) (hmem i).2.2 ω₁ ω₂
      _ = P * (2 * D0 ω₁ ω₂) := by rw [hP, Finset.sum_mul]
  refine ⟨2 + 2 * P, ENNReal.add_ne_top.2 ⟨by norm_num, ENNReal.mul_ne_top (by norm_num) hPt⟩,
    fun ω₁ ω₂ => ?_⟩
  rcases hform with hE | hE
  · rw [hE]
    calc ENNReal.ofReal |S ω₁.1 - S ω₂.1| ≤ P * (2 * D0 ω₁ ω₂) := hS ω₁ ω₂
      _ ≤ (2 + 2 * P) * D0 ω₁ ω₂ := by
          rw [show P * (2 * D0 ω₁ ω₂) = 0 + (2 * P) * D0 ω₁ ω₂ by ring, add_mul]
          gcongr; exact zero_le
  · rw [hE]
    have hu : ENNReal.ofReal |dualTensor keyUnit lockUnit ω₁.1 - dualTensor keyUnit lockUnit ω₂.1| ≤
        2 * D0 ω₁ ω₂ := unit_bound ω₁ ω₂
    have key : ∀ a b : L1I ⊗[ℝ] (L1I × ℝ),
        |(dualTensor keyUnit lockUnit - S) a - (dualTensor keyUnit lockUnit - S) b| ≤
          |dualTensor keyUnit lockUnit a - dualTensor keyUnit lockUnit b| + |S a - S b| := by
      intro a b
      rw [LinearMap.sub_apply, LinearMap.sub_apply,
        show dualTensor keyUnit lockUnit a - S a - (dualTensor keyUnit lockUnit b - S b) =
          (dualTensor keyUnit lockUnit a - dualTensor keyUnit lockUnit b) - (S a - S b) by ring]
      exact abs_sub _ _
    calc ENNReal.ofReal |(dualTensor keyUnit lockUnit - S) ω₁.1 - (dualTensor keyUnit lockUnit - S) ω₂.1|
        ≤ ENNReal.ofReal |dualTensor keyUnit lockUnit ω₁.1 - dualTensor keyUnit lockUnit ω₂.1| +
            ENNReal.ofReal |S ω₁.1 - S ω₂.1| := by
          rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (key ω₁.1 ω₂.1)
      _ ≤ 2 * D0 ω₁ ω₂ + P * (2 * D0 ω₁ ω₂) := add_le_add hu (hS ω₁ ω₂)
      _ = (2 + 2 * P) * D0 ω₁ ω₂ := by ring

end C13Aux

open C13Aux

theorem solution : ¬ keyLock.AB.Fragile keyLock.localMeas := by
  rintro ⟨E, hE, hne⟩
  apply hne
  obtain ⟨K, hK, hb⟩ := E_bound E hE
  apply topOf_eq (keyLock.AB.dist keyLock.localMeas)
    (keyLock.AB.dist (insert (keyLock.AB.twoOutcome E) keyLock.localMeas)) (K + 1)
    (by simp [hK]) (by simp)
  · intro x y
    unfold GPTData.dist
    gcongr
    exact iSup_le fun h => le_iSup_of_le (Set.mem_insert_of_mem _ h) le_rfl
  · intro x y
    have hX : (⨆ g ∈ keyLock.localMeas, ∑ i, ENNReal.ofReal |g.e i x.1 - g.e i y.1|) = 2 * D0 x y := by
      unfold D0 GPTData.dist
      rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    have hF : ∑ i, ENNReal.ofReal |(keyLock.AB.twoOutcome E).e i x.1 - (keyLock.AB.twoOutcome E).e i y.1|
        ≤ 2 * ((K + 1) * D0 x y) := by
      show ∑ i : Fin 2, ENNReal.ofReal |![E, keyLock.AB.unit - E] i x.1 - ![E, keyLock.AB.unit - E] i y.1| ≤ _
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, LinearMap.sub_apply]
      have h1 := hb x y
      have h2 := unit_bound x y
      have h3 : ENNReal.ofReal |keyLock.AB.unit x.1 - E x.1 - (keyLock.AB.unit y.1 - E y.1)| ≤
          ENNReal.ofReal |keyLock.AB.unit x.1 - keyLock.AB.unit y.1| + ENNReal.ofReal |E x.1 - E y.1| := by
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        rw [show keyLock.AB.unit x.1 - E x.1 - (keyLock.AB.unit y.1 - E y.1) =
          (keyLock.AB.unit x.1 - keyLock.AB.unit y.1) - (E x.1 - E y.1) by ring]
        exact abs_sub _ _
      calc ENNReal.ofReal |E x.1 - E y.1| + ENNReal.ofReal |keyLock.AB.unit x.1 - E x.1 - (keyLock.AB.unit y.1 - E y.1)|
          ≤ K * D0 x y + (2 * D0 x y + K * D0 x y) := add_le_add h1 (le_trans h3 (add_le_add h2 h1))
        _ = 2 * ((K + 1) * D0 x y) := by ring
    show (1 / 2 : ℝ≥0∞) * (⨆ g ∈ insert (keyLock.AB.twoOutcome E) keyLock.localMeas,
      ∑ i, ENNReal.ofReal |g.e i x.1 - g.e i y.1|) ≤ (K + 1) * D0 x y
    rw [iSup_insert, hX]
    have hle : 2 * D0 x y ≤ 2 * ((K + 1) * D0 x y) := by
      gcongr
      calc D0 x y = 1 * D0 x y := (one_mul _).symm
        _ ≤ (K + 1) * D0 x y := by gcongr; exact le_add_self
    calc (1 / 2 : ℝ≥0∞) * ((∑ i, ENNReal.ofReal |(keyLock.AB.twoOutcome E).e i x.1 -
          (keyLock.AB.twoOutcome E).e i y.1|) ⊔ 2 * D0 x y)
        ≤ (1 / 2 : ℝ≥0∞) * (2 * ((K + 1) * D0 x y)) := by gcongr; exact sup_le hF hle
      _ = (K + 1) * D0 x y := by
          rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  · exact dist_triangle _ _
  · exact dist_triangle _ _
  · exact dist_self _ _
  · exact dist_self _ _
