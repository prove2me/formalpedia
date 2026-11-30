-- Prove2me | solution 1 for RandomIsetThreshold.Degree.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:17:25.379928+00:00
-- url     : https://prove2.me/submissions/14f60522-9374-4494-8f60-e96a49ce7567

import Mathlib
import Definitions.hex_94.hex_58.Def_RandomIsetThreshold_Degree_ResamplingPath
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L43
noncomputable section
open Classical
variable {n r : ℕ}
def bw (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p
def piw (p : ℝ) (g : Cube n r) : ℝ := ∏ e, bw p (g e)
def kt (p t : ℝ) (a b : Bool) : ℝ := (1 - t) * (if a = b then 1 else 0) + t * bw p b
def Kt (p t : ℝ) (g g' : Cube n r) : ℝ := ∏ e, kt p t (g e) (g' e)
lemma bw_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : 0 ≤ bw p b := by
  cases b <;> simp [bw] <;> linarith
lemma kt_nonneg {p t : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) (a b : Bool) :
    0 ≤ kt p t a b := by
  unfold kt
  have := bw_nonneg h0 h1 b
  have : (0:ℝ) ≤ (if a = b then 1 else 0) := by split_ifs <;> norm_num
  have : 0 ≤ 1 - t := by linarith
  positivity
lemma piw_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (g : Cube n r) : 0 ≤ piw p g :=
  Finset.prod_nonneg fun e _ => bw_nonneg h0 h1 _
lemma Kt_nonneg {p t : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) (g g' : Cube n r) :
    0 ≤ Kt p t g g' :=
  Finset.prod_nonneg fun e _ => kt_nonneg h0 h1 t0 t1 _ _
lemma kt_rev (p t : ℝ) (a b : Bool) : bw p a * kt p t a b = bw p b * kt p t b a := by
  cases a <;> cases b <;> simp [bw, kt] <;> ring
lemma kt_sum (p t : ℝ) (a : Bool) : ∑ b, kt p t a b = 1 := by
  cases a <;> simp [kt, bw] <;> ring
lemma bw_sum (p : ℝ) : ∑ b, bw p b = 1 := by
  simp [bw]
lemma kt_comp (p s : ℝ) (a c : Bool) :
    ∑ b, kt p s a b * kt p s b c = kt p (1 - (1 - s) ^ 2) a c := by
  cases a <;> cases c <;> simp [kt, bw] <;> ring
lemma Kt_rev (p t : ℝ) (g g' : Cube n r) :
    piw p g * Kt p t g g' = piw p g' * Kt p t g' g := by
  unfold piw Kt
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ => kt_rev p t _ _
lemma Kt_rowsum (p t : ℝ) (g : Cube n r) : ∑ g', Kt p t g g' = 1 := by
  unfold Kt
  rw [← Fintype.prod_sum (fun e b => kt p t (g e) b)]
  exact Finset.prod_eq_one fun e _ => kt_sum p t _
lemma piw_sum (p : ℝ) : ∑ g : Cube n r, piw p g = 1 := by
  unfold piw
  rw [← Fintype.prod_sum (fun _ b => bw p b)]
  exact Finset.prod_eq_one fun _ _ => bw_sum p
lemma Kt_comp (p s : ℝ) (x y : Cube n r) :
    ∑ h, Kt p s x h * Kt p s h y = Kt p (1 - (1 - s) ^ 2) x y := by
  unfold Kt
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun e b => kt p s (x e) b * kt p s b (y e))]
  exact Finset.prod_congr rfl fun e _ => kt_comp p s _ _
lemma piw_Kt (p t : ℝ) (x : Cube n r) : ∑ h, piw p h * Kt p t h x = piw p x := by
  simp_rw [Kt_rev p t _ x, ← Finset.mul_sum, Kt_rowsum, mul_one]
def fe (p t : ℝ) (c c' : Bool) (a b : Bool) : ℝ :=
  bw p a * bw t b * (if (if b then a else c) = c' then 1 else 0)
lemma fe_sum (p t : ℝ) (c c' : Bool) : ∑ a, ∑ b, fe p t c c' a b = kt p t c c' := by
  cases c <;> cases c' <;> simp [fe, kt, bw] <;> ring
lemma sum_resample (p t : ℝ) (g g' : Cube n r) :
    ∑ h : Cube n r, ∑ m : Cube n r, piw p h * piw t m * (if resample g h m = g' then 1 else 0)
      = Kt p t g g' := by
  have key : ∀ h m : Cube n r, piw p h * piw t m * (if resample g h m = g' then (1:ℝ) else 0)
      = ∏ e, fe p t (g e) (g' e) (h e) (m e) := by
    intro h m
    unfold fe piw
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_boole]
    congr 1
    have hiff : (resample g h m = g') ↔
        ∀ e ∈ (Finset.univ : Finset (Edge n r)), (if m e then h e else g e) = g' e := by
      simp [funext_iff, resample]
    by_cases H : resample g h m = g'
    · rw [if_pos H, if_pos (hiff.1 H)]
    · rw [if_neg H, if_neg (fun h' => H (hiff.2 h'))]
  simp_rw [key]
  calc ∑ h : Cube n r, ∑ m : Cube n r, ∏ e, fe p t (g e) (g' e) (h e) (m e)
      = ∑ h : Cube n r, ∏ e, ∑ b, fe p t (g e) (g' e) (h e) b := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Fintype.prod_sum (fun e b => fe p t (g e) (g' e) (h e) b)]
    _ = ∏ e, ∑ a, ∑ b, fe p t (g e) (g' e) a b := by
        rw [Fintype.prod_sum (fun e a => ∑ b, fe p t (g e) (g' e) a b)]
    _ = Kt p t g g' := Finset.prod_congr rfl fun e _ => fe_sum p t _ _
lemma bern_real_singleton (p : unitInterval) (b : Bool) :
    (ProbabilityTheory.bernoulliMeasure true false p).real {b} = bw p b := by
  cases b <;> simp [bw]
lemma graphLaw_real_singleton (p : unitInterval) (g : Cube n r) :
    (graphLaw n r p).real {g} = piw (p : ℝ) g := by
  unfold graphLaw piw
  rw [← Set.univ_pi_singleton, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← measureReal_def, bern_real_singleton]
end
end L43
end RandomIsetThreshold.Degree
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L43
noncomputable section
open Classical
variable {n r : ℕ}
lemma measurable_resample3 :
    Measurable (fun x : Cube n r × Cube n r × Cube n r => resample x.1 x.2.1 x.2.2) :=
  measurable_of_countable _
lemma measurable_pathGraph : ∀ i : ℕ, Measurable (fun z : PathSample n r => pathGraph z i)
  | 0 => (measurable_pi_apply 0).comp measurable_fst
  | i + 1 => by
    have h := measurable_pathGraph i
    exact measurable_resample3.comp (h.prodMk (((measurable_pi_apply (i+1)).comp
      measurable_fst).prodMk ((measurable_pi_apply (i+1)).comp measurable_snd)))
def Det {β : Type*} (N : ℕ) (F : PathSample n r → β) : Prop :=
  ∀ z z' : PathSample n r, (∀ j ≤ N, z.1 j = z'.1 j ∧ z.2 j = z'.2 j) → F z = F z'
lemma det_pathGraph : ∀ (i N : ℕ), i ≤ N → Det (n := n) (r := r) N (fun z => pathGraph z i)
  | 0, N, _ => fun z z' h => (h 0 (Nat.zero_le _)).1
  | i+1, N, hi => fun z z' h => by
      show resample (pathGraph z i) (z.1 (i+1)) (z.2 (i+1)) =
        resample (pathGraph z' i) (z'.1 (i+1)) (z'.2 (i+1))
      have e := det_pathGraph i N (by omega) z z' h
      simp only at e
      rw [e, (h (i+1) hi).1, (h (i+1) hi).2]
lemma cyl (p τ : unitInterval) (N : ℕ) (c1 c2 : ℕ → Cube n r) :
    (pathLaw n r p τ).real {z | ∀ j < N, z.1 j = c1 j ∧ z.2 j = c2 j} =
      (∏ j ∈ Finset.range N, piw (p:ℝ) (c1 j)) * ∏ j ∈ Finset.range N, piw (τ:ℝ) (c2 j) := by
  have hset : {z : PathSample n r | ∀ j < N, z.1 j = c1 j ∧ z.2 j = c2 j} =
      (((Finset.range N : Finset ℕ) : Set ℕ).pi (fun j => ({c1 j} : Set (Cube n r)))) ×ˢ
      (((Finset.range N : Finset ℕ) : Set ℕ).pi (fun j => ({c2 j} : Set (Cube n r)))) := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_pi, Finset.coe_range, Set.mem_Iio,
      Set.mem_singleton_iff]
    constructor
    · intro h; exact ⟨fun j hj => (h j hj).1, fun j hj => (h j hj).2⟩
    · rintro ⟨h1, h2⟩ j hj; exact ⟨h1 j hj, h2 j hj⟩
  rw [hset, measureReal_def, pathLaw, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun j _ => measurableSet_singleton _),
    Measure.infinitePi_pi _ (fun j _ => measurableSet_singleton _), ENNReal.toReal_mul,
    ENNReal.toReal_prod, ENNReal.toReal_prod]
  congr 1 <;> refine Finset.prod_congr rfl fun j _ => ?_ <;>
    rw [← measureReal_def, graphLaw_real_singleton]
lemma law0 (p τ : unitInterval) (x : Cube n r) :
    (pathLaw n r p τ).real {z | pathGraph z 0 = x} = piw (p:ℝ) x := by
  have hset : {z : PathSample n r | pathGraph z 0 = x} =
      ((({0} : Finset ℕ) : Set ℕ).pi (fun _ => ({x} : Set (Cube n r)))) ×ˢ Set.univ := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_pi, Finset.coe_singleton,
      Set.mem_singleton_iff, Set.mem_univ, and_true, forall_eq]
    rfl
  rw [hset, measureReal_def, pathLaw, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun j _ => measurableSet_singleton _), measure_univ, mul_one,
    Finset.prod_singleton, ← measureReal_def, graphLaw_real_singleton]
lemma integral_fin {α : Type*} [MeasurableSpace α] {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ν : Measure α) [IsProbabilityMeasure ν] (W : α → Y)
    (hW : Measurable W) (Θ : Y → ℝ) :
    ∫ z, Θ (W z) ∂ν = ∑ y, ν.real {z | W z = y} * Θ y := by
  haveI := Measure.isProbabilityMeasure_map (μ := ν) hW.aemeasurable
  rw [← integral_map hW.aemeasurable (measurable_of_countable Θ).aestronglyMeasurable,
    integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_measureReal_apply hW (measurableSet_singleton y), smul_eq_mul]
  rfl
def UU (N : ℕ) (z : PathSample n r) : Fin (N+1) → Cube n r × Cube n r := fun j => (z.1 j, z.2 j)
def VV (N : ℕ) (z : PathSample n r) : Cube n r × Cube n r := (z.1 (N+1), z.2 (N+1))
lemma measurable_UU (N : ℕ) : Measurable (UU (n := n) (r := r) N) :=
  measurable_pi_lambda _ fun j => ((measurable_pi_apply _).comp measurable_fst).prodMk
    ((measurable_pi_apply _).comp measurable_snd)
lemma measurable_VV (N : ℕ) : Measurable (VV (n := n) (r := r) N) :=
  ((measurable_pi_apply _).comp measurable_fst).prodMk ((measurable_pi_apply _).comp measurable_snd)
def cc (N : ℕ) (u : Fin (N+1) → Cube n r × Cube n r) (v : Cube n r × Cube n r) :
    ℕ → Cube n r × Cube n r := fun j => if h : j < N+1 then u ⟨j, h⟩ else v
lemma setU (N : ℕ) (u : Fin (N+1) → Cube n r × Cube n r) (v : Cube n r × Cube n r) :
    {z : PathSample n r | UU N z = u} =
      {z | ∀ j < N+1, z.1 j = (cc N u v j).1 ∧ z.2 j = (cc N u v j).2} := by
  ext z
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro rfl j hj
    simp [cc, hj, UU]
  · intro h
    funext ⟨j, hj⟩
    have := h j hj
    simp only [cc, hj, dif_pos] at this
    exact Prod.ext this.1 this.2
lemma setUV (N : ℕ) (u : Fin (N+1) → Cube n r × Cube n r) (v : Cube n r × Cube n r) :
    {z : PathSample n r | UU N z = u ∧ VV N z = v} =
      {z | ∀ j < N+2, z.1 j = (cc N u v j).1 ∧ z.2 j = (cc N u v j).2} := by
  ext z
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨rfl, rfl⟩ j hj
    by_cases h : j < N+1
    · simp [cc, h, UU]
    · have : j = N+1 := by omega
      subst this
      simp [cc, VV]
  · intro h
    refine ⟨?_, ?_⟩
    · funext ⟨j, hj⟩
      have := h j (by omega)
      simp only [cc, hj, dif_pos] at this
      exact Prod.ext this.1 this.2
    · have := h (N+1) (by omega)
      simp only [cc, lt_irrefl, dif_neg, not_false_eq_true] at this
      exact Prod.ext this.1 this.2
lemma joint (p τ : unitInterval) (N : ℕ) (u : Fin (N+1) → Cube n r × Cube n r)
    (v : Cube n r × Cube n r) :
    (pathLaw n r p τ).real {z | UU N z = u ∧ VV N z = v} =
      (pathLaw n r p τ).real {z | UU N z = u} * (piw (p:ℝ) v.1 * piw (τ:ℝ) v.2) := by
  rw [setUV, setU N u v, cyl p τ (N+2) (fun j => (cc N u v j).1) (fun j => (cc N u v j).2),
    cyl p τ (N+1) (fun j => (cc N u v j).1) (fun j => (cc N u v j).2),
    Finset.prod_range_succ, Finset.prod_range_succ (fun j => piw (τ:ℝ) (cc N u v j).2)]
  have : cc N u v (N+1) = v := by simp [cc]
  rw [this]
  ring
lemma sum_kernel (p τ : ℝ) (g : Cube n r) (φ : Cube n r → ℝ) :
    ∑ v : Cube n r × Cube n r, piw p v.1 * piw τ v.2 * φ (resample g v.1 v.2) =
      ∑ y, Kt p τ g y * φ y := by
  simp_rw [← sum_resample, Finset.sum_mul]
  rw [Fintype.sum_prod_type]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single (resample g h m)]
  · simp
  · intro b _ hb
    rw [if_neg (Ne.symm hb)]
    simp
  · intro h'; exact absurd (Finset.mem_univ _) h'
theorem markov_step (p τ : unitInterval) (N : ℕ) (Ξ : PathSample n r → Cube n r → ℝ)
    (hΞ : ∀ y, Det N (fun z => Ξ z y)) :
    ∫ z, Ξ z (pathGraph z (N+1)) ∂(pathLaw n r p τ) =
      ∫ z, ∑ y, Kt p τ (pathGraph z N) y * Ξ z y ∂(pathLaw n r p τ) := by
  let zOf : (Fin (N+1) → Cube n r × Cube n r) → PathSample n r :=
    fun u => (fun j => (cc N u (u 0) j).1, fun j => (cc N u (u 0) j).2)
  have hz : ∀ z : PathSample n r, ∀ j ≤ N,
      z.1 j = (zOf (UU N z)).1 j ∧ z.2 j = (zOf (UU N z)).2 j := by
    intro z j hj
    simp [zOf, cc, UU, show j < N+1 by omega]
  let Θ : (Fin (N+1) → Cube n r × Cube n r) × (Cube n r × Cube n r) → ℝ :=
    fun q => Ξ (zOf q.1) (resample (pathGraph (zOf q.1) N) q.2.1 q.2.2)
  have h1 : ∀ z, Ξ z (pathGraph z (N+1)) = Θ (UU N z, VV N z) := by
    intro z
    have e1 := hΞ (resample (pathGraph z N) (z.1 (N+1)) (z.2 (N+1))) z (zOf (UU N z)) (hz z)
    have e2 := det_pathGraph N N le_rfl z (zOf (UU N z)) (hz z)
    simp only at e1 e2
    show Ξ z (resample (pathGraph z N) (z.1 (N+1)) (z.2 (N+1))) = _
    rw [e1, e2]
    rfl
  let Θ' : (Fin (N+1) → Cube n r × Cube n r) → ℝ :=
    fun u => ∑ y, Kt p τ (pathGraph (zOf u) N) y * Ξ (zOf u) y
  have h2 : ∀ z, ∑ y, Kt p τ (pathGraph z N) y * Ξ z y = Θ' (UU N z) := by
    intro z
    have e2 := det_pathGraph N N le_rfl z (zOf (UU N z)) (hz z)
    simp only at e2
    simp only [Θ']
    rw [e2]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e3 := hΞ y z (zOf (UU N z)) (hz z)
    simp only at e3
    rw [e3]
  have hW : Measurable (fun z : PathSample n r => (UU N z, VV N z)) :=
    (measurable_UU N).prodMk (measurable_VV N)
  rw [show (fun z => Ξ z (pathGraph z (N+1))) = fun z => Θ (UU N z, VV N z) from funext h1,
    show (fun z => ∑ y, Kt p τ (pathGraph z N) y * Ξ z y) = fun z => Θ' (UU N z) from funext h2,
    integral_fin _ _ hW, integral_fin _ _ (measurable_UU N), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hset : ∀ v, {z : PathSample n r | (UU N z, VV N z) = (u, v)} =
      {z | UU N z = u ∧ VV N z = v} := by
    intro v; ext z; simp [Prod.ext_iff]
  simp_rw [hset, joint]
  simp only [Θ, Θ']
  rw [← sum_kernel]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring
end
end L43
end RandomIsetThreshold.Degree
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L43
noncomputable section
open Classical
variable {n r : ℕ}
def Av (A : Cube n r → Prop) (g : Cube n r) : ℝ := if A g then 1 else 0
def phi (A : Cube n r → Prop) (R : Cube n r → Cube n r → Prop) (x y : Cube n r) : ℝ :=
  if R x y ∧ A y then 1 else 0
def Mop (p τ : ℝ) (A : Cube n r → Prop) (R : Cube n r → Cube n r → Prop)
    (v : Cube n r → ℝ) (x : Cube n r) : ℝ :=
  ∑ y, Kt p τ x y * phi A R x y * v y
def FN (A : Cube n r → Prop) (R : Cube n r → Cube n r → Prop) (N : ℕ) (z : PathSample n r) : ℝ :=
  Av A (pathGraph z 0) * ∏ i ∈ Finset.range N, phi A R (pathGraph z i) (pathGraph z (i+1))
lemma det_FN (A : Cube n r → Prop) (R : Cube n r → Cube n r → Prop) (N : ℕ) :
    Det N (FN A R N) := by
  intro z z' h
  have e0 := det_pathGraph 0 N (Nat.zero_le _) z z' h
  simp only at e0
  unfold FN
  rw [e0]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have e1 := det_pathGraph i N (by omega) z z' h
  have e2 := det_pathGraph (i+1) N (by omega) z z' h
  simp only at e1 e2
  rw [e1, e2]
lemma integral_G0 (p τ : unitInterval) (Θ : Cube n r → ℝ) :
    ∫ z, Θ (pathGraph z 0) ∂(pathLaw n r p τ) = ∑ x, piw (p:ℝ) x * Θ x := by
  have h := integral_fin (pathLaw n r p τ) (fun z => pathGraph z 0) (measurable_pathGraph 0) Θ
  rw [h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [law0]
theorem chain (p τ : unitInterval) (A : Cube n r → Prop) (R : Cube n r → Cube n r → Prop) :
    ∀ (N : ℕ) (v : Cube n r → ℝ),
    ∫ z, FN A R N z * v (pathGraph z N) ∂(pathLaw n r p τ) =
      ∑ x, piw (p:ℝ) x * Av A x * ((Mop p τ A R)^[N] v) x
  | 0, v => by
    simp only [FN, Finset.range_zero, Finset.prod_empty, mul_one, Function.iterate_zero, id]
    rw [integral_G0 p τ (fun g => Av A g * v g)]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  | N+1, v => by
    have hstep : (fun z => FN A R (N+1) z * v (pathGraph z (N+1))) = fun z =>
        FN A R N z * (phi A R (pathGraph z N) (pathGraph z (N+1)) * v (pathGraph z (N+1))) := by
      funext z
      simp only [FN, Finset.prod_range_succ]
      ring
    rw [hstep]
    have hm := markov_step p τ N (fun z y => FN A R N z * (phi A R (pathGraph z N) y * v y)) (by
      intro y z z' h
      have e1 := det_FN A R N z z' h
      have e2 := det_pathGraph N N le_rfl z z' h
      simp only at e1 e2 ⊢
      rw [e1, e2])
    rw [hm]
    have : (fun z => ∑ y, Kt p τ (pathGraph z N) y *
        (FN A R N z * (phi A R (pathGraph z N) y * v y))) =
        fun z => FN A R N z * (Mop p τ A R v) (pathGraph z N) := by
      funext z
      simp only [Mop, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [this, chain p τ A R N (Mop p τ A R v), Function.iterate_succ_apply]
lemma FN_eq (A : Cube n r → Prop) (R : Cube n r → Cube n r → Prop) (N : ℕ) (z : PathSample n r) :
    FN A R N z = if (A (pathGraph z 0) ∧ ∀ i < N, R (pathGraph z i) (pathGraph z (i+1)) ∧
      A (pathGraph z (i+1))) then 1 else 0 := by
  unfold FN Av phi
  rw [Finset.prod_boole]
  simp only [Finset.mem_range]
  by_cases h0 : A (pathGraph z 0) <;>
    by_cases h1 : ∀ i < N, R (pathGraph z i) (pathGraph z (i+1)) ∧ A (pathGraph z (i+1)) <;>
    simp [h0, h1]
theorem prob_chain (p τ : unitInterval) (A : Cube n r → Prop) (R : Cube n r → Cube n r → Prop)
    (N : ℕ) (hS : MeasurableSet {z : PathSample n r | A (pathGraph z 0) ∧ ∀ i < N,
      R (pathGraph z i) (pathGraph z (i+1)) ∧ A (pathGraph z (i+1))}) :
    (pathLaw n r p τ).real {z : PathSample n r | A (pathGraph z 0) ∧ ∀ i < N,
      R (pathGraph z i) (pathGraph z (i+1)) ∧ A (pathGraph z (i+1))} =
      ∑ x, piw (p:ℝ) x * Av A x * ((Mop p τ A R)^[N] (fun _ => 1)) x := by
  rw [← integral_indicator_one hS, ← chain p τ A R N (fun _ => 1)]
  congr 1
  funext z
  rw [FN_eq, mul_one, Set.indicator_apply]
  simp only [Set.mem_setOf_eq, Pi.one_apply]
theorem prob_unstable (p τ : unitInterval) (R : Cube n r → Cube n r → Prop)
    (hS : MeasurableSet {z : PathSample n r | ¬ R (pathGraph z 0) (pathGraph z 1)}) :
    (pathLaw n r p τ).real {z : PathSample n r | ¬ R (pathGraph z 0) (pathGraph z 1)} =
      ∑ x, piw (p:ℝ) x * ∑ y, Kt p τ x y * (if R x y then 0 else 1) := by
  rw [← integral_indicator_one hS]
  have h1 : (fun z => ({z : PathSample n r | ¬ R (pathGraph z 0) (pathGraph z 1)}).indicator
      (1 : PathSample n r → ℝ) z) = fun z =>
      (fun z y => if R (pathGraph z 0) y then (0:ℝ) else 1) z (pathGraph z (0+1)) := by
    funext z
    rw [Set.indicator_apply]
    simp only [Set.mem_setOf_eq, Pi.one_apply, zero_add]
    split_ifs <;> simp_all
  rw [h1]
  have hm := markov_step p τ 0 (fun z y => if R (pathGraph z 0) y then (0:ℝ) else 1) (by
    intro y z z' h
    have e := det_pathGraph 0 0 le_rfl z z' h
    simp only at e ⊢
    rw [e])
  rw [hm]
  exact integral_G0 p τ (fun g => ∑ y, Kt p τ g y * (if R g y then 0 else 1))
theorem prob_graph (p : unitInterval) (A : Cube n r → Prop) :
    (graphLaw n r p).real {g | A g} = ∑ x, piw (p:ℝ) x * Av A x := by
  rw [← integral_indicator_one (MeasurableSet.of_discrete)]
  have h := integral_fin (graphLaw n r p) (fun g => g) measurable_id (Av A)
  have h2 : (fun g => ({g : Cube n r | A g}).indicator (1 : Cube n r → ℝ) g) = fun g => Av A g := by
    funext g
    rw [Set.indicator_apply]
    simp only [Set.mem_setOf_eq, Pi.one_apply, Av]
  rw [h2, h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show {z : Cube n r | z = x} = {x} from rfl, graphLaw_real_singleton]
lemma wjensen {X : Type*} [Fintype X] (ρ w : X → ℝ) (h0 : ∀ x, 0 ≤ ρ x) (h1 : ∑ x, ρ x ≤ 1) :
    (∑ x, ρ x * w x) ^ 2 ≤ ∑ x, ρ x * w x ^ 2 := by
  set m := ∑ x, ρ x * w x
  have hnn : 0 ≤ ∑ x, ρ x * (w x - m) ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (h0 x) (sq_nonneg _)
  have hexp : ∑ x, ρ x * (w x - m) ^ 2 =
      ∑ x, ρ x * w x ^ 2 - 2 * m * ∑ x, ρ x * w x + m ^ 2 * ∑ x, ρ x := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hS0 : 0 ≤ ∑ x, ρ x := Finset.sum_nonneg fun x _ => h0 x
  nlinarith [sq_nonneg m, mul_le_mul_of_nonneg_left h1 (sq_nonneg m)]
variable (p τ : ℝ) (A : Cube n r → Prop) (R : Cube n r → Cube n r → Prop)
lemma selfadj (hR : ∀ x y, R x y ↔ R y x) (u v : Cube n r → ℝ) :
    ∑ x, piw p x * Av A x * u x * Mop p τ A R v x =
      ∑ x, piw p x * Av A x * Mop p τ A R u x * v x := by
  have hW : ∀ x y, piw p x * Av A x * (Kt p τ x y * phi A R x y) =
      piw p y * Av A y * (Kt p τ y x * phi A R y x) := by
    intro x y
    have hk := Kt_rev p τ x y
    have hr' : R y x ↔ R x y := hR y x
    unfold Av phi
    by_cases ha : A x <;> by_cases hb : A y <;> by_cases hr : R x y <;>
      simp [ha, hb, hr, hr'] <;> linarith [hk]
  calc ∑ x, piw p x * Av A x * u x * Mop p τ A R v x
      = ∑ x, ∑ y, piw p x * Av A x * (Kt p τ x y * phi A R x y) * (u x * v y) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Mop, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ x, ∑ y, piw p y * Av A y * (Kt p τ y x * phi A R y x) * (u x * v y) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [hW x y]
    _ = ∑ y, ∑ x, piw p y * Av A y * (Kt p τ y x * phi A R y x) * (u x * v y) :=
        Finset.sum_comm
    _ = ∑ x, piw p x * Av A x * Mop p τ A R u x * v x := by
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [Mop, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by ring
lemma selfadj_iter (hR : ∀ x y, R x y ↔ R y x) (u : Cube n r → ℝ) :
    ∀ (N : ℕ) (v : Cube n r → ℝ), ∑ x, piw p x * Av A x * u x * ((Mop p τ A R)^[N] v) x =
      ∑ x, piw p x * Av A x * ((Mop p τ A R)^[N] u) x * v x
  | 0, v => by simp
  | N+1, v => by
    rw [Function.iterate_succ_apply, selfadj_iter hR u N (Mop p τ A R v), selfadj p τ A R hR,
      ← Function.iterate_succ_apply' (Mop p τ A R)]
def aN (N : ℕ) : ℝ := ∑ x, piw p x * Av A x * ((Mop p τ A R)^[N] (fun _ => 1)) x
lemma Av_nonneg (g : Cube n r) : 0 ≤ Av A g := by unfold Av; split_ifs <;> norm_num
lemma Av_le (g : Cube n r) : Av A g ≤ 1 := by unfold Av; split_ifs <;> norm_num
lemma doubling (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hR : ∀ x y, R x y ↔ R y x) (N : ℕ) :
    aN p τ A R N ^ 2 ≤ aN p τ A R (N + N) := by
  set w := (Mop p τ A R)^[N] (fun _ => 1)
  have h1 : aN p τ A R (N + N) = ∑ x, (piw p x * Av A x) * w x ^ 2 := by
    unfold aN
    rw [Function.iterate_add]
    have := selfadj_iter p τ A R hR (fun _ => 1) N w
    simp only [mul_one, Function.comp_apply] at this ⊢
    rw [this]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1]
  have h2 : aN p τ A R N = ∑ x, (piw p x * Av A x) * w x := rfl
  rw [h2]
  apply wjensen
  · intro x; exact mul_nonneg (piw_nonneg hp0 hp1 x) (Av_nonneg A x)
  · calc ∑ x, piw p x * Av A x ≤ ∑ x, piw p x :=
          Finset.sum_le_sum fun x _ => by
            have := piw_nonneg hp0 hp1 x; have := Av_le A x; nlinarith
      _ = 1 := piw_sum p
lemma quad_ge (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht0 : 0 ≤ τ) (ht1 : τ ≤ 1) (a : Cube n r → ℝ) :
    (∑ x, piw p x * a x) ^ 2 ≤ ∑ x, ∑ y, piw p x * Kt p τ x y * a x * a y := by
  set s := 1 - Real.sqrt (1 - τ)
  have hs : τ = 1 - (1 - s) ^ 2 := by
    simp only [s, sub_sub_cancel]
    rw [Real.sq_sqrt (by linarith)]; ring
  have hK : ∀ x y : Cube n r, Kt p τ x y = ∑ h, Kt p s x h * Kt p s h y := by
    intro x y; rw [Kt_comp, ← hs]
  set b : Cube n r → ℝ := fun h => ∑ x, Kt p s h x * a x
  have hL : ∑ x, ∑ y, piw p x * Kt p τ x y * a x * a y = ∑ h, piw p h * b h ^ 2 := by
    calc ∑ x, ∑ y, piw p x * Kt p τ x y * a x * a y
        = ∑ x, ∑ y, ∑ h, piw p h * Kt p s h x * Kt p s h y * a x * a y := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [hK x y, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun h _ => ?_
          have := Kt_rev p s x h
          linear_combination (Kt p s h y * a x * a y) * this
      _ = ∑ x, ∑ h, ∑ y, piw p h * Kt p s h x * Kt p s h y * a x * a y :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ h, ∑ x, ∑ y, piw p h * Kt p s h x * Kt p s h y * a x * a y := Finset.sum_comm
      _ = ∑ h, piw p h * b h ^ 2 := by
          refine Finset.sum_congr rfl fun h _ => ?_
          simp only [b, sq, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  have hM : ∑ h, piw p h * b h = ∑ x, piw p x * a x := by
    simp only [b, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← piw_Kt p s x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun h _ => by ring
  rw [hL, ← hM]
  exact wjensen _ _ (fun x => piw_nonneg hp0 hp1 x) (le_of_eq (piw_sum p))
lemma base_ineq (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht0 : 0 ≤ τ) (ht1 : τ ≤ 1) :
    (∑ x, piw p x * Av A x) ^ 2 - ∑ x, piw p x * ∑ y, Kt p τ x y * (if R x y then 0 else 1)
      ≤ aN p τ A R 1 := by
  have hq := quad_ge p τ hp0 hp1 ht0 ht1 (Av A)
  have key : ∑ x, ∑ y, piw p x * Kt p τ x y * Av A x * Av A y -
      ∑ x, piw p x * ∑ y, Kt p τ x y * (if R x y then 0 else 1) ≤ aN p τ A R 1 := by
    unfold aN
    simp only [Function.iterate_one, Mop, mul_one, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have hπ := piw_nonneg hp0 hp1 x
    have hk := Kt_nonneg hp0 hp1 ht0 ht1 x y
    have hpk := mul_nonneg hπ hk
    have : Av A x * Av A y - (if R x y then 0 else 1) ≤ Av A x * phi A R x y := by
      unfold Av phi
      by_cases ha : A x <;> by_cases hb : A y <;> by_cases hr : R x y <;> simp [ha, hb, hr]
    nlinarith
  linarith
end
end L43
end RandomIsetThreshold.Degree
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L43
noncomputable section
open Classical
variable {n r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
lemma fub {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (X × Ω)) (hS : MeasurableSet S) :
    (ν.prod μ).real S = ∫ s, (ν ((fun x => (x, s)) ⁻¹' S)).toReal ∂μ := by
  rw [measureReal_def, Measure.prod_apply_symm hS, integral_toReal
    (measurable_measure_prodMk_right hS).aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)]
lemma intg (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    (hb : ∀ s, |X s| ≤ 1) : Integrable X μ :=
  (integrable_const (1:ℝ)).mono' hX.aestronglyMeasurable (ae_of_all _ fun s => by
    rw [Real.norm_eq_abs]; exact hb s)
lemma jensen_sq (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    (h0 : ∀ s, 0 ≤ X s) (h1 : ∀ s, X s ≤ 1) : (∫ s, X s ∂μ) ^ 2 ≤ ∫ s, X s ^ 2 ∂μ := by
  set m := ∫ s, X s ∂μ
  have iX : Integrable X μ := intg μ X hX fun s => abs_le.mpr ⟨by linarith [h0 s], h1 s⟩
  have iX2 : Integrable (fun s => X s ^ 2) μ := intg μ _ (hX.pow_const 2) fun s => by
    rw [abs_le]; constructor <;> nlinarith [h0 s, h1 s]
  have hnn : 0 ≤ ∫ s, (X s - m) ^ 2 ∂μ := integral_nonneg fun s => sq_nonneg _
  have heq : ∫ s, (X s - m) ^ 2 ∂μ = ∫ s, X s ^ 2 ∂μ - m ^ 2 := by
    have : (fun s => (X s - m) ^ 2) = fun s => X s ^ 2 - (2 * m * X s - m ^ 2) := by
      funext s; ring
    have i3 : Integrable (fun s => 2 * m * X s - m ^ 2) μ :=
      (iX.const_mul (2 * m)).sub (integrable_const _)
    have i4 : Integrable (fun s => 2 * m * X s) μ := iX.const_mul (2 * m)
    rw [this, integral_sub iX2 i3, integral_sub i4 (integrable_const _), integral_const_mul,
      integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    ring
  linarith
def SN (A : Ω → Cube n r → Prop) (R : Ω → Cube n r → Cube n r → Prop) (N : ℕ) :
    Set (PathSample n r × Ω) :=
  {q | A q.2 (pathGraph q.1 0) ∧ ∀ i < N, R q.2 (pathGraph q.1 i) (pathGraph q.1 (i+1)) ∧
    A q.2 (pathGraph q.1 (i+1))}
lemma msA (A : Ω → Cube n r → Prop) (hA : ∀ x, MeasurableSet {s | A s x}) (i : ℕ) :
    MeasurableSet {q : PathSample n r × Ω | A q.2 (pathGraph q.1 i)} := by
  have : {q : PathSample n r × Ω | A q.2 (pathGraph q.1 i)} =
      ⋃ x, ((fun z => pathGraph z i) ⁻¹' {x}) ×ˢ {s | A s x} := by
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨x, hx, h⟩ => hx ▸ h⟩
  rw [this]
  exact MeasurableSet.iUnion fun x =>
    ((measurable_pathGraph i) (measurableSet_singleton x)).prod (hA x)
lemma msR (R : Ω → Cube n r → Cube n r → Prop) (hR : ∀ x y, MeasurableSet {s | R s x y})
    (i j : ℕ) :
    MeasurableSet {q : PathSample n r × Ω | R q.2 (pathGraph q.1 i) (pathGraph q.1 j)} := by
  have : {q : PathSample n r × Ω | R q.2 (pathGraph q.1 i) (pathGraph q.1 j)} =
      ⋃ x, ⋃ y, (((fun z => pathGraph z i) ⁻¹' {x}) ∩ ((fun z => pathGraph z j) ⁻¹' {y}))
        ×ˢ {s | R s x y} := by
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_preimage,
      Set.mem_singleton_iff, Set.mem_inter_iff]
    exact ⟨fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩, fun ⟨x, y, ⟨hx, hy⟩, h⟩ => hx ▸ hy ▸ h⟩
  rw [this]
  exact MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y =>
    (((measurable_pathGraph i) (measurableSet_singleton x)).inter
      ((measurable_pathGraph j) (measurableSet_singleton y))).prod (hR x y)
lemma msSN (A : Ω → Cube n r → Prop) (R : Ω → Cube n r → Cube n r → Prop)
    (hA : ∀ x, MeasurableSet {s | A s x}) (hR : ∀ x y, MeasurableSet {s | R s x y}) (N : ℕ) :
    MeasurableSet (SN A R N) := by
  have : SN A R N = {q : PathSample n r × Ω | A q.2 (pathGraph q.1 0)} ∩
      ⋂ i ∈ Finset.range N,
        ({q : PathSample n r × Ω | R q.2 (pathGraph q.1 i) (pathGraph q.1 (i+1))} ∩
          {q : PathSample n r × Ω | A q.2 (pathGraph q.1 (i+1))}) := by
    ext q
    simp only [SN, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range]
  rw [this]
  exact (msA A hA 0).inter (Finset.measurableSet_biInter _ fun i _ =>
    (msR R hR i (i+1)).inter (msA A hA (i+1)))
lemma SN_anti (A : Ω → Cube n r → Prop) (R : Ω → Cube n r → Cube n r → Prop) {N N' : ℕ}
    (h : N ≤ N') : SN A R N' ⊆ SN A R N := fun q hq =>
  ⟨hq.1, fun i hi => hq.2 i (by omega)⟩
theorem generic (p τ : unitInterval) (A : Ω → Cube n r → Prop)
    (R : Ω → Cube n r → Cube n r → Prop)
    (hA : ∀ x, MeasurableSet {s | A s x}) (hR : ∀ x y, MeasurableSet {s | R s x y})
    (hsym : ∀ s x y, R s x y ↔ R s y x)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℕ) (hT : 1 ≤ T) :
    (max ((((graphLaw n r p).prod μ).real {q | A q.2 q.1}) ^ 2 -
      ((pathLaw n r p τ).prod μ).real {q | ¬ R q.2 (pathGraph q.1 0) (pathGraph q.1 1)}) 0)
        ^ (2 * T) ≤ ((pathLaw n r p τ).prod μ).real (SN A R T) := by
  set ν := pathLaw n r p τ
  have hp0 : (0:ℝ) ≤ p := p.2.1
  have hp1 : (p:ℝ) ≤ 1 := p.2.2
  have ht0 : (0:ℝ) ≤ τ := τ.2.1
  have ht1 : (τ:ℝ) ≤ 1 := τ.2.2
  set F : ℕ → Ω → ℝ := fun N s => (ν ((fun x => (x, s)) ⁻¹' SN A R N)).toReal with hFdef
  have hSN := msSN A R hA hR
  have hFm : ∀ N, Measurable (F N) := fun N =>
    (measurable_measure_prodMk_right (hSN N)).ennreal_toReal
  have hF0 : ∀ N s, 0 ≤ F N s := fun N s => ENNReal.toReal_nonneg
  have hF1 : ∀ N s, F N s ≤ 1 := fun N s => measureReal_le_one
  have hFa : ∀ N s, F N s = aN (p:ℝ) (τ:ℝ) (A s) (R s) N := by
    intro N s
    exact prob_chain p τ (A s) (R s) N (measurable_prodMk_right (hSN N))
  have hFint : ∀ N, ((pathLaw n r p τ).prod μ).real (SN A R N) = ∫ s, F N s ∂μ :=
    fun N => fub ν μ _ (hSN N)
  set Ssucc : Set (Cube n r × Ω) := {q | A q.2 q.1}
  have hSs : MeasurableSet Ssucc := by
    have : Ssucc = ⋃ x, ({x} : Set (Cube n r)) ×ˢ {s | A s x} := by
      ext q
      simp only [Ssucc, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨x, hx, h⟩ => hx ▸ h⟩
    rw [this]
    exact MeasurableSet.iUnion fun x => (measurableSet_singleton x).prod (hA x)
  set B : Ω → ℝ := fun s => ((graphLaw n r p) ((fun x => (x, s)) ⁻¹' Ssucc)).toReal
  have hBm : Measurable B := (measurable_measure_prodMk_right hSs).ennreal_toReal
  have hB0 : ∀ s, 0 ≤ B s := fun s => ENNReal.toReal_nonneg
  have hB1 : ∀ s, B s ≤ 1 := fun s => measureReal_le_one
  have hBa : ∀ s, B s = ∑ x, piw (p:ℝ) x * Av (A s) x := fun s => prob_graph p (A s)
  have hBint : ((graphLaw n r p).prod μ).real Ssucc = ∫ s, B s ∂μ := fub _ μ _ hSs
  set Sc : Set (PathSample n r × Ω) := {q | ¬ R q.2 (pathGraph q.1 0) (pathGraph q.1 1)}
  have hSc : MeasurableSet Sc := (msR R hR 0 1).compl
  set C : Ω → ℝ := fun s => (ν ((fun x => (x, s)) ⁻¹' Sc)).toReal
  have hCm : Measurable C := (measurable_measure_prodMk_right hSc).ennreal_toReal
  have hC0 : ∀ s, 0 ≤ C s := fun s => ENNReal.toReal_nonneg
  have hC1 : ∀ s, C s ≤ 1 := fun s => measureReal_le_one
  have hCa : ∀ s, C s = ∑ x, piw (p:ℝ) x * ∑ y, Kt p τ x y * (if R s x y then 0 else 1) :=
    fun s => prob_unstable p τ (R s) (measurable_prodMk_right hSc)
  have hCint : ((pathLaw n r p τ).prod μ).real Sc = ∫ s, C s ∂μ := fub ν μ _ hSc
  have iF : ∀ N, Integrable (F N) μ := fun N =>
    intg μ _ (hFm N) fun s => abs_le.mpr ⟨by linarith [hF0 N s], hF1 N s⟩
  have iF2 : ∀ N, Integrable (fun s => F N s ^ 2) μ := fun N =>
    intg μ _ ((hFm N).pow_const 2) fun s => by
      rw [abs_le]; constructor <;> nlinarith [hF0 N s, hF1 N s]
  have iB2 : Integrable (fun s => B s ^ 2) μ :=
    intg μ _ (hBm.pow_const 2) fun s => by
      rw [abs_le]; constructor <;> nlinarith [hB0 s, hB1 s]
  have iC : Integrable C μ := intg μ _ hCm fun s => abs_le.mpr ⟨by linarith [hC0 s], hC1 s⟩
  set M := max ((((graphLaw n r p).prod μ).real Ssucc) ^ 2 -
      ((pathLaw n r p τ).prod μ).real Sc) 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM1 : M ≤ 1 := by
    apply max_le _ zero_le_one
    have h1 : ((graphLaw n r p).prod μ).real Ssucc ≤ 1 := measureReal_le_one
    have h0 : 0 ≤ ((graphLaw n r p).prod μ).real Ssucc := measureReal_nonneg
    have h2 : 0 ≤ ((pathLaw n r p τ).prod μ).real Sc := measureReal_nonneg
    nlinarith
  have key : ∀ j : ℕ, M ^ (2 ^ j) ≤ ∫ s, F (2 ^ j) s ∂μ := by
    intro j
    induction j with
    | zero =>
      simp only [pow_zero, pow_one]
      apply max_le
      · rw [hBint, hCint]
        have hpt : ∀ s, B s ^ 2 - C s ≤ F 1 s := by
          intro s
          rw [hBa, hCa, hFa]
          exact base_ineq (p:ℝ) (τ:ℝ) (A s) (R s) hp0 hp1 ht0 ht1
        have hi : ∫ s, B s ^ 2 - C s ∂μ ≤ ∫ s, F 1 s ∂μ :=
          integral_mono (iB2.sub iC) (iF 1) hpt
        rw [integral_sub iB2 iC] at hi
        have hj := jensen_sq μ B hBm hB0 hB1
        linarith
      · exact integral_nonneg fun s => hF0 1 s
    | succ j ih =>
      have hpt : ∀ s, F (2 ^ j) s ^ 2 ≤ F (2 ^ (j+1)) s := by
        intro s
        rw [hFa, hFa, show 2 ^ (j+1) = 2 ^ j + 2 ^ j by ring]
        exact doubling (p:ℝ) (τ:ℝ) (A s) (R s) hp0 hp1 (hsym s) _
      have hi : ∫ s, F (2 ^ j) s ^ 2 ∂μ ≤ ∫ s, F (2 ^ (j+1)) s ∂μ :=
        integral_mono (iF2 _) (iF _) hpt
      have hj := jensen_sq μ (F (2 ^ j)) (hFm _) (hF0 _) (hF1 _)
      have hMj : 0 ≤ M ^ (2 ^ j) := pow_nonneg hM0 _
      have hsq : (M ^ (2 ^ j)) ^ 2 ≤ (∫ s, F (2 ^ j) s ∂μ) ^ 2 := pow_le_pow_left₀ hMj ih 2
      calc M ^ (2 ^ (j+1)) = (M ^ (2 ^ j)) ^ 2 := by rw [← pow_mul, pow_succ]
        _ ≤ _ := by linarith
  set j := Nat.log 2 T + 1
  have hTj : T ≤ 2 ^ j := (Nat.lt_pow_succ_log_self (by norm_num) T).le
  have h2j : 2 ^ j ≤ 2 * T := by
    have := Nat.pow_log_le_self 2 (show T ≠ 0 by omega)
    simp only [j, pow_succ]
    omega
  calc M ^ (2 * T) ≤ M ^ (2 ^ j) := pow_le_pow_of_le_one hM0 hM1 h2j
    _ ≤ ∫ s, F (2 ^ j) s ∂μ := key j
    _ = ((pathLaw n r p τ).prod μ).real (SN A R (2 ^ j)) := (hFint _).symm
    _ ≤ ((pathLaw n r p τ).prod μ).real (SN A R T) := measureReal_mono (SN_anti A R hTj)
end
end L43
end RandomIsetThreshold.Degree
open MeasureTheory
open scoped ENNReal BigOperators
universe u_lemma_4_3
namespace RandomIsetThreshold.Degree
namespace L43
noncomputable section
open Classical
variable {n r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
lemma meas_sqDist (f : Cube n r → Ω → Vector n) (hf : SeedMeasurable f) (x : Cube n r)
    (w : Ω → Vector n) (hw : ∀ v, Measurable fun s => w s v) :
    Measurable fun s => sqDist (f x s) (w s) := by
  unfold sqDist
  exact Finset.measurable_sum _ fun v _ =>
    (((measurable_pi_apply v).comp (hf x)).sub (hw v)).pow_const 2
lemma ms_success (p : unitInterval) (ε γ : ℝ) (f : Cube n r → Ω → Vector n)
    (hf : SeedMeasurable f) (x : Cube n r) :
    MeasurableSet {s | Success ε γ p x (f x s)} := by
  have : {s | Success ε γ p x (f x s)} = ⋃ I : Finset (Fin n),
      {s | Independent x I ∧ (1 + ε) * scale n r p ≤ (I.card : ℝ) ∧
        sqDist (f x s) (indicator I) ≤ γ * I.card} := by
    ext s
    simp only [Success, Close, Set.mem_setOf_eq, Set.mem_iUnion]
  rw [this]
  refine MeasurableSet.iUnion fun I => ?_
  by_cases h : Independent x I ∧ (1 + ε) * scale n r p ≤ (I.card : ℝ)
  · have e : {s | Independent x I ∧ (1 + ε) * scale n r p ≤ (I.card : ℝ) ∧
        sqDist (f x s) (indicator I) ≤ γ * I.card} =
        {s | sqDist (f x s) (indicator I) ≤ γ * I.card} := by
      ext s
      simp only [Set.mem_setOf_eq]
      exact ⟨fun h' => h'.2.2, fun h' => ⟨h.1, h.2, h'⟩⟩
    rw [e]
    exact measurableSet_le (meas_sqDist f hf x _ fun v => measurable_const) measurable_const
  · have e : {s | Independent x I ∧ (1 + ε) * scale n r p ≤ (I.card : ℝ) ∧
        sqDist (f x s) (indicator I) ≤ γ * I.card} = ∅ := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h' => h ⟨h'.1, h'.2.1⟩
    rw [e]
    exact MeasurableSet.empty
lemma ms_stable (f : Cube n r → Ω → Vector n) (hf : SeedMeasurable f) (c : ℝ)
    (x y : Cube n r) : MeasurableSet {s | Real.sqrt (sqDist (f x s) (f y s)) ≤ c} :=
  measurableSet_le (Real.continuous_sqrt.measurable.comp
    (meas_sqDist f hf x (f y) fun v => (measurable_pi_apply v).comp (hf y))) measurable_const
lemma sqDist_comm' {m : ℕ} (a b : Vector m) : sqDist a b = sqDist b a := by
  unfold sqDist
  exact Finset.sum_congr rfl fun v _ => by ring
lemma horizon_pos (n r : ℕ) (hn : 4 ≤ n) (p : unitInterval) (ε κ : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (hκ : 0 < κ ∧ κ < 1 / Real.exp 1) (ξ : ℝ) (hreg : Regime n r p (Real.exp 1) ξ) :
    1 ≤ horizon n r p ε κ := by
  have he : (2:ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1:ℝ); linarith
  have hN : (0:ℝ) < (n:ℝ) ^ (r - 1) := pow_pos (by exact_mod_cast (by omega : 0 < n)) _
  have hp_ge : Real.exp 1 ≤ (n:ℝ) ^ (r - 1) * p := by
    have := hreg.1
    rw [div_le_iff₀ hN] at this
    linarith
  have hp_pos : (0:ℝ) < p := by
    by_contra hc
    push Not at hc
    have : (n:ℝ) ^ (r - 1) * p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hN.le hc
    linarith
  have hrp : 0 < Real.rpow (n:ℝ) (-ξ) := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
  have hp_lt : (p:ℝ) < 1 := by have := hreg.2; linarith
  have hlog1 : 0 < Real.log ((n:ℝ) ^ (r - 1) * p) := Real.log_pos (by linarith)
  have hlog2 : 0 < -Real.log (1 - (p:ℝ)) := by
    have := Real.log_neg (by linarith : (0:ℝ) < 1 - p) (by linarith); linarith
  have hfac : (0:ℝ) < (Nat.factorial (r - 2) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hscale : 0 < scale n r p := by
    unfold scale
    exact Real.rpow_pos_of_pos (div_pos (mul_pos hfac hlog1) hlog2) _
  have hκ1 : κ < 1 := by
    have : 1 / Real.exp 1 < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith [hκ.2]
  have hnoise : 0 < noiseRate n r p κ := by
    unfold noiseRate
    exact div_pos (Real.log_pos ((one_lt_div hκ.1).mpr hκ1)) (mul_pos hp_pos (pow_pos hscale _))
  have hbl : 0 < blockLength n r p κ := by
    unfold blockLength
    refine Nat.ceil_pos.mpr (div_pos (Real.log_pos ?_) hnoise)
    rw [one_lt_div (by linarith)]
    linarith
  have hbc : 0 < blockCount ε := by
    unfold blockCount
    exact Nat.ceil_pos.mpr (div_pos (by norm_num) (pow_pos hε.1 2))
  unfold horizon
  exact Nat.mul_pos hbl hbc
end
end L43
end RandomIsetThreshold.Degree
open RandomIsetThreshold.Degree RandomIsetThreshold.Degree.L43 in
theorem solution
(n r : ℕ) (hr : 2 ≤ r) (hn : 4 ≤ n) (p : unitInterval)
    (ε κ : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (hκ : 0 < κ ∧ κ < 1 / Real.exp 1)
    (ξ : ℝ) (hξ : 0 < ξ ∧ ξ ≤ 1 / 2)
    (hreg : Regime n r p (Real.exp 1) ξ)
    (hτ : noiseRate n r p κ ≤ 1 / 2)
    {Ω : Type u_lemma_4_3} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (f : Cube n r → Ω → Vector n) (hf : SeedMeasurable f)
 :
    (max (successProbability p μ f ε (tolerance ε) ^ 2 -
      sectionProbability (n := n) (r := r) p κ μ (eventS01 p ε f)ᶜ) 0) ^ (2 * horizon n r p ε κ) ≤
    sectionProbability (n := n) (r := r) p κ μ (eventE p ε κ f ∩ eventS p ε κ f) := by
  set A : Ω → Cube n r → Prop := fun s g => Success ε (tolerance ε) p g (f g s) with hAdef
  set R : Ω → Cube n r → Cube n r → Prop := fun s x y =>
    Real.sqrt (sqDist (f x s) (f y s)) ≤ stabilityCoefficient ε * Real.sqrt (ε * scale n r p)
    with hRdef
  have hA : ∀ x, MeasurableSet {s | A s x} := fun x => ms_success p ε _ f hf x
  have hR : ∀ x y, MeasurableSet {s | R s x y} := fun x y => ms_stable f hf _ x y
  have hsym : ∀ s x y, R s x y ↔ R s y x := by
    intro s x y
    simp only [hRdef]
    rw [sqDist_comm']
  have hT := horizon_pos n r hn p ε κ hε hκ ξ hreg
  have hG := generic p (rateParameter n r p κ) A R hA hR hsym μ (horizon n r p ε κ) hT
  have hES : eventE p ε κ f ∩ eventS p ε κ f = SN A R (horizon n r p ε κ) := by
    ext q
    simp only [eventE, eventS, SN, Set.mem_inter_iff, Set.mem_setOf_eq, hAdef, hRdef]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1 0 (Nat.zero_le _), fun i hi => ⟨h2 i hi, h1 (i+1) hi⟩⟩
    · rintro ⟨h0, h⟩
      refine ⟨fun i hi => ?_, fun i hi => (h i hi).1⟩
      cases i with
      | zero => exact h0
      | succ i => exact (h i (by omega)).2
  have hS01 : (eventS01 p ε f)ᶜ =
      {q : PathSample n r × Ω | ¬ R q.2 (pathGraph q.1 0) (pathGraph q.1 1)} := by
    ext q
    simp only [eventS01, Set.mem_compl_iff, Set.mem_setOf_eq, hRdef]
  unfold sectionProbability successProbability
  rw [hES, hS01]
  exact hG
