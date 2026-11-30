-- Prove2me | solution 1 for EthierKurtz.simplex_diffusion_generation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T13:23:12.363804+00:00
-- url     : https://prove2.me/submissions/6174d40b-9bf5-4f20-924f-ad119201da56

import Theorems.hex_60.hex_ce.Thm_EthierKurtz_feller_generation_of_positive_maximum
import Theorems.hex_60.hex_2b.Thm_EthierKurtz_simplexDiffusionOperator_nonpos_of_isMax
import Theorems.hex_70.hex_29.Thm_EthierKurtz_simplex_diffusion_poly_range_dense
import Definitions.hex_1d.hex_cf.Def_EthierKurtz_IsStronglyContinuousContractionSemigroup
import Definitions.hex_42.hex_bb.Def_EthierKurtz_WFState
import Definitions.hex_82.hex_09.Def_EthierKurtz_simplexDiffusionGraph

open Filter
open scoped Topology BigOperators ContDiff NNReal

namespace EthierKurtz.SimplexMain
open EthierKurtz

section FellerBCF

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

local notation "B" => BoundedContinuousFunction X ℝ

theorem feller_bcf (G : Submodule ℝ (B × B))
    (hpmp : ∀ fg ∈ G, ∀ x, (∀ y, fg.1 y ≤ fg.1 x) → 0 ≤ fg.1 x → fg.2 x ≤ 0)
    (hdense : Dense (Prod.fst '' (G : Set (B × B))))
    (hrange : ∃ r : ℝ, 0 < r ∧
      Dense ((fun fg : B × B => r • fg.1 - fg.2) '' (G : Set _)))
    (hone : ((1 : B), (0 : B)) ∈ closure (G : Set (B × B))) :
    ∃ T : ℝ → B →L[ℝ] B,
      IsStronglyContinuousContractionSemigroup T ∧
      (∀ t : ℝ, 0 ≤ t → ∀ f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ T t f x) ∧
      (∀ t : ℝ, 0 ≤ t → T t 1 = 1) ∧
      (∀ f g, Tendsto (fun t : ℝ => t⁻¹ • (T t f - f))
        (𝓝[>] (0 : ℝ)) (𝓝 g) ↔ (f, g) ∈ closure (G : Set (B × B))) := by
  set e := ContinuousMap.linearIsometryBoundedOfCompact X ℝ ℝ with he
  have eapp : ∀ (f : C(X, ℝ)) (x : X), e f x = f x := fun f x => rfl
  have esapp : ∀ (f : B) (x : X), e.symm f x = f x := fun f x => rfl
  let L : (C(X, ℝ) × C(X, ℝ)) →ₗ[ℝ] (B × B) :=
    LinearMap.prodMap e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap
  have hL : ∀ p : C(X, ℝ) × C(X, ℝ), L p = (e p.1, e p.2) := fun p => rfl
  let h2 : (C(X, ℝ) × C(X, ℝ)) ≃ₜ (B × B) := e.toHomeomorph.prodCongr e.toHomeomorph
  have hh2 : ∀ p, h2 p = L p := fun p => rfl
  set GC := G.comap L with hGC
  have hGCset : (GC : Set (C(X, ℝ) × C(X, ℝ))) = h2 ⁻¹' (G : Set (B × B)) := by
    ext p; simp only [Set.mem_preimage, SetLike.mem_coe, hh2]; rfl
  have hpmpC : ∀ fg ∈ GC, ∀ x, (∀ y, fg.1 y ≤ fg.1 x) → 0 ≤ fg.1 x → fg.2 x ≤ 0 := by
    intro fg hfg x hmax h0
    have := hpmp (L fg) hfg x (fun y => by simpa [hL, eapp] using hmax y) (by simpa [hL, eapp] using h0)
    simpa [hL, eapp] using this
  have dense_symm : ∀ s : Set B, Dense s → Dense (e.symm '' s) := by
    intro s hs
    rw [dense_iff_closure_eq] at hs ⊢
    have := e.symm.toHomeomorph.image_closure s
    simp only [LinearIsometryEquiv.coe_toHomeomorph] at this
    rw [← this, hs, Set.image_univ_of_surjective e.symm.surjective]
  have hdenseC : Dense (Prod.fst '' (GC : Set (C(X, ℝ) × C(X, ℝ)))) := by
    refine (dense_symm _ hdense).mono ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨(e.symm p.1, e.symm p.2), ?_, rfl⟩
    show L _ ∈ G
    rw [hL]; simpa using hp
  obtain ⟨r, hr, hrg⟩ := hrange
  have hrangeC : Dense ((fun fg : C(X, ℝ) × C(X, ℝ) => r • fg.1 - fg.2) '' (GC : Set _)) := by
    refine (dense_symm _ hrg).mono ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨(e.symm p.1, e.symm p.2), ?_, ?_⟩
    · show L _ ∈ G
      rw [hL]; simpa using hp
    · simp
  have hcl : ∀ p : C(X, ℝ) × C(X, ℝ),
      p ∈ closure (GC : Set _) ↔ L p ∈ closure (G : Set (B × B)) := by
    intro p
    rw [hGCset, ← h2.preimage_closure, Set.mem_preimage, hh2]
  have honeC : ((1 : C(X, ℝ)), (0 : C(X, ℝ))) ∈ closure (GC : Set (C(X, ℝ) × C(X, ℝ))) := by
    rw [hcl, hL]
    have h1 : e 1 = 1 := by ext x; simp [eapp]
    simpa [h1] using hone
  obtain ⟨T, ⟨hT0, hTs, hTn, hTc⟩, hpos, hcons, hgen⟩ :=
    feller_generation_of_positive_maximum GC hpmpC hdenseC ⟨r, hr, hrangeC⟩ honeC
  let eL : C(X, ℝ) →L[ℝ] B := e.toContinuousLinearEquiv.toContinuousLinearMap
  let eS : B →L[ℝ] C(X, ℝ) := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have eLapp : ∀ f, eL f = e f := fun f => rfl
  have eSapp : ∀ f, eS f = e.symm f := fun f => rfl
  refine ⟨fun t => eL.comp ((T t).comp eS), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · ext f x
    simp [hT0, eLapp, eSapp, eapp, esapp]
  · intro s t hs ht
    ext f x
    simp [hTs s t hs ht, eLapp, eSapp]
  · intro t ht
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
    simp only [ContinuousLinearMap.comp_apply, eLapp, eSapp, LinearIsometryEquiv.norm_map]
    calc ‖T t (e.symm f)‖ ≤ ‖T t‖ * ‖e.symm f‖ := (T t).le_opNorm _
      _ ≤ 1 * ‖e.symm f‖ := by gcongr; exact hTn t ht
      _ = 1 * ‖f‖ := by rw [LinearIsometryEquiv.norm_map]
  · intro f
    have := (eL.continuous.tendsto _).comp (hTc (eS f))
    simpa [Function.comp_def, eLapp, eSapp] using this
  · intro t ht f hf x
    simpa [eLapp, eSapp, eapp] using hpos t ht (e.symm f) (fun y => by simpa [esapp] using hf y) x
  · intro t ht
    have h1 : e.symm 1 = 1 := by ext x; simp [esapp]
    have h2' : e 1 = 1 := by ext x; simp [eapp]
    ext x
    simp [eLapp, eSapp, h1, hcons t ht, h2']
  · intro f g
    have key : (fun t : ℝ => t⁻¹ • ((eL.comp ((T t).comp eS)) f - f))
        = fun t => e (t⁻¹ • (T t (e.symm f) - e.symm f)) := by
      funext t; simp [eLapp, eSapp, map_sub, map_smul]
    have hg' := hgen (e.symm f) (e.symm g)
    rw [hcl, hL] at hg'
    simp only [LinearIsometryEquiv.apply_symm_apply] at hg'
    rw [key, ← hg']
    have hemb := e.toHomeomorph.isInducing.tendsto_nhds_iff
      (f := fun t : ℝ => t⁻¹ • (T t (e.symm f) - e.symm f)) (l := 𝓝[>] (0:ℝ)) (y := e.symm g)
    rw [hemb]
    simp [Function.comp_def]

end FellerBCF
section Ops

variable {d : ℕ}

theorem fderiv_fderiv_apply_eq' (f : (Fin d → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (x v w : Fin d → ℝ) :
    fderiv ℝ (fun y => fderiv ℝ f y w) x v = fderiv ℝ (fderiv ℝ f) x v w := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hdf1 : Differentiable ℝ (fderiv ℝ f) := hf1.differentiable (by norm_num)
  rw [fderiv_clm_apply (hdf1 x) (differentiableAt_const w)]
  simp

/-- The operator in terms of the second Fréchet derivative. -/
theorem op_eq (b : WFState d → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (x : WFState d) :
    simplexDiffusionOperator b f x =
      (1 / 2 : ℝ) * (∑ i, ∑ j, x.val i * ((if i = j then 1 else 0) - x.val j) *
        fderiv ℝ (fderiv ℝ f) x.val (Pi.single i 1) (Pi.single j 1)) +
      ∑ i, b x i * fderiv ℝ f x.val (Pi.single i 1) := by
  unfold simplexDiffusionOperator
  simp only [fderiv_fderiv_apply_eq' f hf]

theorem fderiv_add_fun (f g : (Fin d → ℝ) → ℝ) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) : fderiv ℝ (fun y => f y + g y) = fderiv ℝ f + fderiv ℝ g := by
  funext y; exact fderiv_add (hf y) (hg y)

theorem fderiv_smul_fun (c : ℝ) (f : (Fin d → ℝ) → ℝ) (hf : Differentiable ℝ f) :
    fderiv ℝ (fun y => c * f y) = c • fderiv ℝ f := by
  funext y; exact fderiv_const_mul (hf y) c

theorem op_add (b : WFState d → Fin d → ℝ) (f g : (Fin d → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (x : WFState d) :
    simplexDiffusionOperator b (fun y => f y + g y) x =
      simplexDiffusionOperator b f x + simplexDiffusionOperator b g x := by
  have hfg : ContDiff ℝ 2 (fun y => f y + g y) := hf.add hg
  rw [op_eq b _ hfg, op_eq b _ hf, op_eq b _ hg]
  have h1 := fderiv_add_fun f g (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num))
  have hf1 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hg1 : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h2 : fderiv ℝ (fderiv ℝ (fun y => f y + g y)) x.val =
      fderiv ℝ (fderiv ℝ f) x.val + fderiv ℝ (fderiv ℝ g) x.val := by
    rw [h1]; exact fderiv_add (hf1 _) (hg1 _)
  rw [h2, h1]
  simp only [ContinuousLinearMap.add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

theorem op_smul (b : WFState d → Fin d → ℝ) (c : ℝ) (f : (Fin d → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (x : WFState d) :
    simplexDiffusionOperator b (fun y => c * f y) x = c * simplexDiffusionOperator b f x := by
  have hcf : ContDiff ℝ 2 (fun y => c * f y) := contDiff_const.mul hf
  rw [op_eq b _ hcf, op_eq b _ hf]
  have h1 := fderiv_smul_fun c f (hf.differentiable (by norm_num))
  have hf1 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h2 : fderiv ℝ (fderiv ℝ (fun y => c * f y)) x.val = c • fderiv ℝ (fderiv ℝ f) x.val := by
    rw [h1]; exact fderiv_const_smul (hf1 _) c
  rw [h2, h1]
  simp only [ContinuousLinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  have e1 : ∑ i, ∑ j, x.val i * ((if i = j then 1 else 0) - x.val j) *
        (c * fderiv ℝ (fderiv ℝ f) x.val (Pi.single i 1) (Pi.single j 1)) =
      c * ∑ i, ∑ j, x.val i * ((if i = j then 1 else 0) - x.val j) *
        fderiv ℝ (fderiv ℝ f) x.val (Pi.single i 1) (Pi.single j 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  have e2 : ∑ i, b x i * (c * fderiv ℝ f x.val (Pi.single i 1)) =
      c * ∑ i, b x i * fderiv ℝ f x.val (Pi.single i 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [e1, e2]; ring

theorem op_const (b : WFState d → Fin d → ℝ) (c : ℝ) (x : WFState d) :
    simplexDiffusionOperator b (fun _ => c) x = 0 := by
  unfold simplexDiffusionOperator
  simp

theorem continuous_op (b : WFState d → Fin d → ℝ) (hb : Continuous b)
    (f : (Fin d → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) :
    Continuous (fun x : WFState d => simplexDiffusionOperator b f x) := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hc2 : Continuous (fderiv ℝ (fderiv ℝ f)) := hf1.continuous_fderiv (by norm_num)
  have hc1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  simp_rw [op_eq b f hf]
  refine Continuous.add (continuous_const.mul ?_) ?_
  · refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    refine Continuous.mul (Continuous.mul ?_ ?_) ?_
    · exact (continuous_apply i).comp continuous_subtype_val
    · exact continuous_const.sub ((continuous_apply j).comp continuous_subtype_val)
    · exact ((hc2.comp continuous_subtype_val).clm_apply continuous_const).clm_apply
        continuous_const
  · refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ ?_
    · exact (continuous_apply i).comp hb
    · exact (hc1.comp continuous_subtype_val).clm_apply continuous_const

end Ops

section Compact

theorem isCompact_simplexSet (d : ℕ) :
    IsCompact {p : Fin d → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i ≤ 1} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h1 : IsClosed {p : Fin d → ℝ | ∀ i, 0 ≤ p i} := by
      have : {p : Fin d → ℝ | ∀ i, 0 ≤ p i} = ⋂ i, {p : Fin d → ℝ | 0 ≤ p i} := by
        ext p; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {p : Fin d → ℝ | ∑ i, p i ≤ 1} :=
      isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  · refine (Metric.isBounded_closedBall (x := (0 : Fin d → ℝ)) (r := 1)).subset ?_
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hp.1 i)]
    calc p i ≤ ∑ j, p j := Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
      _ ≤ 1 := hp.2

instance compactSpace_WFState (d : ℕ) : CompactSpace (WFState d) :=
  isCompact_iff_compactSpace.mp (isCompact_simplexSet d)

end Compact

section Poly

variable {d : ℕ}

theorem contDiff_eval_poly (n : WithTop ℕ∞) (p : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ n (fun y : Fin d → ℝ => MvPolynomial.eval y p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (contDiff_apply ℝ ℝ i)

/-- The coordinate functions on the simplex. -/
def coordFun (i : Fin d) : C(WFState d, ℝ) :=
  ⟨fun x => x.val i, (continuous_apply i).comp continuous_subtype_val⟩

theorem aeval_coord_apply (p : MvPolynomial (Fin d) ℝ) (x : WFState d) :
    (MvPolynomial.aeval (fun i => coordFun i) p : C(WFState d, ℝ)) x =
      MvPolynomial.eval x.val p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, ContinuousMap.add_apply, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, ContinuousMap.mul_apply, hp, MvPolynomial.aeval_X,
      MvPolynomial.eval_X]
    rfl

theorem dense_poly_functions :
    Dense {f : C(WFState d, ℝ) | ∃ p : MvPolynomial (Fin d) ℝ,
      ∀ x : WFState d, f x = MvPolynomial.eval x.val p} := by
  set A : Subalgebra ℝ C(WFState d, ℝ) :=
    (MvPolynomial.aeval (fun i => coordFun i) : MvPolynomial (Fin d) ℝ →ₐ[ℝ] _).range with hA
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 this
    refine ⟨coordFun i, ⟨coordFun i, ⟨MvPolynomial.X i, by simp⟩, rfl⟩, ?_⟩
    simpa [coordFun] using hi
  have h := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hcl : closure (A : Set C(WFState d, ℝ)) = Set.univ := by
    rw [← Subalgebra.topologicalClosure_coe, h]; rfl
  refine (dense_iff_closure_eq.2 hcl).mono ?_
  rintro f ⟨p, rfl⟩
  exact ⟨p, fun x => aeval_coord_apply p x⟩

end Poly

section Graph

variable {d : ℕ}

local notation "BB" => BoundedContinuousFunction (WFState d) ℝ

theorem graph_zero_mem (b : WFState d → Fin d → ℝ) :
    ((0 : BB), (0 : BB)) ∈ simplexDiffusionGraph b := by
  refine ⟨fun _ => 0, contDiff_const, fun x => rfl, fun x => ?_⟩
  rw [op_const]; rfl

theorem graph_add_mem (b : WFState d → Fin d → ℝ) {p q : BB × BB}
    (hp : p ∈ simplexDiffusionGraph b) (hq : q ∈ simplexDiffusionGraph b) :
    p + q ∈ simplexDiffusionGraph b := by
  obtain ⟨F, hF, h1, h2⟩ := hp
  obtain ⟨G, hG, k1, k2⟩ := hq
  refine ⟨fun y => F y + G y, hF.add hG, fun x => ?_, fun x => ?_⟩
  · simp [h1 x, k1 x]
  · rw [op_add b F G hF hG]; simp [h2 x, k2 x]

theorem graph_smul_mem (b : WFState d → Fin d → ℝ) (c : ℝ) {p : BB × BB}
    (hp : p ∈ simplexDiffusionGraph b) : c • p ∈ simplexDiffusionGraph b := by
  obtain ⟨F, hF, h1, h2⟩ := hp
  refine ⟨fun y => c * F y, contDiff_const.mul hF, fun x => ?_, fun x => ?_⟩
  · simp [h1 x]
  · rw [op_smul b c F hF]; simp [h2 x]

/-- The diffusion graph as a submodule. -/
def graphSub (b : WFState d → Fin d → ℝ) : Submodule ℝ (BB × BB) where
  carrier := simplexDiffusionGraph b
  add_mem' hp hq := graph_add_mem b hp hq
  zero_mem' := graph_zero_mem b
  smul_mem' c _ hp := graph_smul_mem b c hp

/-- The polynomial part of the diffusion graph as a submodule. -/
def polySub (b : WFState d → Fin d → ℝ) : Submodule ℝ (BB × BB) where
  carrier := {fg | fg ∈ simplexDiffusionGraph b ∧ ∃ p : MvPolynomial (Fin d) ℝ,
    ∀ x : WFState d, fg.1 x = MvPolynomial.eval x.val p}
  add_mem' := by
    rintro a c ⟨ha, p, hp⟩ ⟨hc, q, hq⟩
    exact ⟨graph_add_mem b ha hc, p + q, fun x => by simp [hp x, hq x]⟩
  zero_mem' := ⟨graph_zero_mem b, 0, fun x => by simp⟩
  smul_mem' := by
    rintro c a ⟨ha, p, hp⟩
    exact ⟨graph_smul_mem b c ha, MvPolynomial.C c * p, fun x => by simp [hp x]⟩

theorem graph_pmp (b : WFState d → Fin d → ℝ)
    (hfaces : ∀ x : WFState d, ∀ i : Fin d, x.val i = 0 → 0 ≤ b x i)
    (htop : ∀ x : WFState d, (∑ i, x.val i) = 1 → (∑ i, b x i) ≤ 0) :
    ∀ fg ∈ simplexDiffusionGraph b, ∀ x, (∀ y, fg.1 y ≤ fg.1 x) → fg.2 x ≤ 0 := by
  rintro fg ⟨F, hF, h1, h2⟩ x hmax
  rw [h2 x]
  exact simplexDiffusionOperator_nonpos_of_isMax b hfaces htop F hF x
    (fun y => by rw [← h1 y, ← h1 x]; exact hmax y)

theorem exists_graph_of_contDiff (b : WFState d → Fin d → ℝ) (hb : Continuous b)
    (F : (Fin d → ℝ) → ℝ) (hF : ContDiff ℝ 2 F) :
    ∃ fg ∈ simplexDiffusionGraph b, ∀ x : WFState d, fg.1 x = F x.val := by
  let f : BB := BoundedContinuousFunction.mkOfCompact
    ⟨fun x : WFState d => F x.val, (hF.continuous).comp continuous_subtype_val⟩
  let g : BB := BoundedContinuousFunction.mkOfCompact
    ⟨fun x : WFState d => simplexDiffusionOperator b F x, continuous_op b hb F hF⟩
  exact ⟨(f, g), ⟨F, hF, fun x => rfl, fun x => rfl⟩, fun x => rfl⟩

end Graph

section Diss

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

local notation "B" => BoundedContinuousFunction X ℝ

theorem dissipative_of_pmp' (G : Submodule ℝ (B × B))
    (hpmp : ∀ fg ∈ G, ∀ x, (∀ y, fg.1 y ≤ fg.1 x) → fg.2 x ≤ 0)
    (r : ℝ) (hr : 0 ≤ r) : ∀ p ∈ G, r * ‖p.1‖ ≤ ‖r • p.1 - p.2‖ := by
  intro p hp
  rcases isEmpty_or_nonempty X with hX | hX
  · have : p.1 = 0 := by ext x; exact (IsEmpty.false x).elim
    simp [this]
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_norm.comp p.1.continuous).continuousOn
  have hnorm : ‖p.1‖ = |p.1 x| := by
    refine le_antisymm ((BoundedContinuousFunction.norm_le (abs_nonneg _)).2 fun y => ?_)
      (by simpa [Real.norm_eq_abs] using p.1.norm_coe_le_norm x)
    have := hx (Set.mem_univ y)
    simpa [Real.norm_eq_abs] using this
  have key : ∀ q ∈ G, q.1 x = ‖q.1‖ → r * ‖q.1‖ ≤ ‖r • q.1 - q.2‖ := by
    intro q hq hqx
    have hmax : ∀ y, q.1 y ≤ q.1 x := fun y => by
      rw [hqx]; exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using q.1.norm_coe_le_norm y)
    have h2 := hpmp q hq x hmax
    calc r * ‖q.1‖ ≤ r * q.1 x - q.2 x := by rw [hqx]; linarith
      _ = (r • q.1 - q.2) x := by simp
      _ ≤ ‖r • q.1 - q.2‖ := (le_abs_self _).trans
          (by simpa [Real.norm_eq_abs] using (r • q.1 - q.2).norm_coe_le_norm x)
  rcases le_or_gt 0 (p.1 x) with h | h
  · exact key p hp (by rw [hnorm, abs_of_nonneg h])
  · have := key (-p) (G.neg_mem hp) (by simp [hnorm, abs_of_neg h])
    have e : r • (-p).1 - (-p).2 = -(r • p.1 - p.2) := by simp [smul_neg]; abel
    rw [e, norm_neg] at this
    simpa using this

theorem dissipative_closure_of_pmp' (G : Submodule ℝ (B × B))
    (hpmp : ∀ fg ∈ G, ∀ x, (∀ y, fg.1 y ≤ fg.1 x) → fg.2 x ≤ 0)
    (r : ℝ) (hr : 0 ≤ r) :
    ∀ p ∈ closure (G : Set (B × B)), r * ‖p.1‖ ≤ ‖r • p.1 - p.2‖ := by
  have hcl : IsClosed {p : B × B | r * ‖p.1‖ ≤ ‖r • p.1 - p.2‖} :=
    isClosed_le (continuous_const.mul (continuous_norm.comp continuous_fst))
      (continuous_norm.comp ((continuous_fst.const_smul r).sub continuous_snd))
  exact closure_minimal (fun p hp => dissipative_of_pmp' G hpmp r hr p hp) hcl

end Diss

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- If `G' ≤ G`, the closure of `G` is dissipative for `r > 0`, and `r - G'` has dense
range, then `G'` and `G` have the same closure. -/
theorem closure_eq_of_dissipative_of_denseRange (G' G : Submodule ℝ (E × E)) (hle : G' ≤ G)
    (r : ℝ) (hr : 0 < r)
    (hdiss : ∀ p ∈ closure (G : Set (E × E)), r * ‖p.1‖ ≤ ‖r • p.1 - p.2‖)
    (hrange : Dense ((fun fg : E × E => r • fg.1 - fg.2) '' (G' : Set (E × E)))) :
    closure (G' : Set (E × E)) = closure (G : Set (E × E)) := by
  have hsub : closure (G' : Set (E × E)) ⊆ closure (G : Set (E × E)) := closure_mono hle
  refine le_antisymm hsub ?_
  set H := G'.topologicalClosure with hH
  have : CompleteSpace H := (G'.isClosed_topologicalClosure).completeSpace_coe
  let L0 : (E × E) →L[ℝ] E := r • ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E
  let L : H →L[ℝ] E := L0.comp H.subtypeL
  have hL : ∀ p : H, L p = r • (p : E × E).1 - (p : E × E).2 := fun p => rfl
  have hbound : ∀ p : H, ‖p‖ ≤ (1 / r + 2) * ‖L p‖ := by
    intro p
    have hp : (p : E × E) ∈ closure (G : Set (E × E)) := hsub p.2
    have h1 := hdiss _ hp
    rw [← hL] at h1
    have h1' : ‖(p : E × E).1‖ ≤ ‖L p‖ / r := by rw [le_div_iff₀ hr]; linarith
    have h2 : ‖(p : E × E).2‖ ≤ 2 * ‖L p‖ := by
      have : (p : E × E).2 = r • (p : E × E).1 - L p := by rw [hL]; abel
      rw [this]
      calc ‖r • (p : E × E).1 - L p‖ ≤ ‖r • (p : E × E).1‖ + ‖L p‖ := norm_sub_le _ _
        _ = r * ‖(p : E × E).1‖ + ‖L p‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
        _ ≤ 2 * ‖L p‖ := by linarith
    have hn : ‖p‖ = max ‖(p : E × E).1‖ ‖(p : E × E).2‖ := by
      rw [Submodule.coe_norm]; rfl
    rw [hn]
    have hLn := norm_nonneg (L p)
    have : ‖L p‖ / r = (1 / r) * ‖L p‖ := by ring
    refine max_le ?_ ?_
    · nlinarith [one_div_pos.2 hr]
    · nlinarith [one_div_pos.2 hr]
  have hanti : AntilipschitzWith (Real.toNNReal (1 / r + 2)) L :=
    L.antilipschitz_of_bound (fun p => by
      rw [Real.coe_toNNReal _ (by positivity)]; exact hbound p)
  have hclosed : IsClosed (Set.range L) := hanti.isClosed_range L.uniformContinuous
  have hrange' : Set.range L = Set.univ := by
    have hd : Dense (Set.range L) := hrange.mono (by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨⟨q, subset_closure hq⟩, rfl⟩)
    rw [← hclosed.closure_eq, hd.closure_eq]
  intro p hp
  obtain ⟨q, hq⟩ : ∃ q : H, L q = r • p.1 - p.2 := by
    have : r • p.1 - p.2 ∈ Set.range L := by rw [hrange']; trivial
    exact this
  have hd : p - (q : E × E) ∈ closure (G : Set (E × E)) :=
    (G.topologicalClosure.sub_mem hp (hsub q.2) : _)
  have h0 := hdiss _ hd
  have hz : r • (p - (q : E × E)).1 - (p - (q : E × E)).2 = 0 := by
    rw [hL] at hq
    simp only [Prod.fst_sub, Prod.snd_sub, smul_sub]
    have : r • p.1 - r • (q : E × E).1 - (p.2 - (q : E × E).2) =
        (r • p.1 - p.2) - (r • (q : E × E).1 - (q : E × E).2) := by abel
    rw [this, hq, sub_self]
  rw [hz, norm_zero] at h0
  have h1 : (p - (q : E × E)).1 = 0 := by
    have : ‖(p - (q : E × E)).1‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (p - (q : E × E)).1]) (norm_nonneg _)
    exact norm_eq_zero.1 this
  have h2 : (p - (q : E × E)).2 = 0 := by
    have := hz; rw [h1, smul_zero, zero_sub, neg_eq_zero] at this; exact this
  have : p = q := sub_eq_zero.1 (Prod.ext h1 h2)
  rw [this]; exact q.2

end Abstract

end EthierKurtz.SimplexMain

open EthierKurtz EthierKurtz.SimplexMain

theorem solution (d : ℕ) (hd : 0 < d)
    (b : WFState d → Fin d → ℝ)
    (hLipschitz : ∃ L : ℝ≥0, LipschitzWith L b)
    (hfaces : ∀ x : WFState d, ∀ i : Fin d, x.val i = 0 → 0 ≤ b x i)
    (htop : ∀ x : WFState d, (∑ i, x.val i) = 1 → (∑ i, b x i) ≤ 0) :
    let graph := simplexDiffusionGraph b
    let A := closure graph
    (∀ f g₁ g₂, (f, g₁) ∈ A → (f, g₂) ∈ A → g₁ = g₂) ∧
    (∃ T : ℝ → BoundedContinuousFunction (WFState d) ℝ →L[ℝ]
        BoundedContinuousFunction (WFState d) ℝ,
      IsStronglyContinuousContractionSemigroup T ∧
      (∀ t : ℝ, 0 ≤ t → ∀ f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ T t f x) ∧
      (∀ t : ℝ, 0 ≤ t → T t 1 = 1) ∧
      (∀ f g, Tendsto (fun t : ℝ => t⁻¹ • (T t f - f))
        (𝓝[>] (0 : ℝ)) (𝓝 g) ↔ (f, g) ∈ A)) ∧
    closure {fg : BoundedContinuousFunction (WFState d) ℝ ×
        BoundedContinuousFunction (WFState d) ℝ |
      fg ∈ graph ∧ ∃ p : MvPolynomial (Fin d) ℝ,
        ∀ x : WFState d, fg.1 x = MvPolynomial.eval x.val p} = A := by
  intro graph A
  obtain ⟨L, hL⟩ := hLipschitz
  have hb : Continuous b := hL.continuous
  set Gp := polySub b with hGp
  set Gf := graphSub b with hGf
  have hGp_set : (Gp : Set _) = {fg : BoundedContinuousFunction (WFState d) ℝ ×
      BoundedContinuousFunction (WFState d) ℝ |
      fg ∈ graph ∧ ∃ p : MvPolynomial (Fin d) ℝ,
        ∀ x : WFState d, fg.1 x = MvPolynomial.eval x.val p} := rfl
  have hrange0 := simplex_diffusion_poly_range_dense d hd b ⟨L, hL⟩ hfaces htop
  have hrange : Dense ((fun fg : BoundedContinuousFunction (WFState d) ℝ ×
      BoundedContinuousFunction (WFState d) ℝ => (1:ℝ) • fg.1 - fg.2) '' (Gp : Set _)) := by
    simp only [one_smul]; rw [hGp_set]; exact hrange0
  have hle : Gp ≤ Gf := fun p hp => hp.1
  have hpmp : ∀ fg ∈ Gf, ∀ x, (∀ y, fg.1 y ≤ fg.1 x) → fg.2 x ≤ 0 :=
    fun fg hfg => graph_pmp b hfaces htop fg hfg
  have hdiss := dissipative_closure_of_pmp' Gf hpmp 1 zero_le_one
  have hcl : closure (Gp : Set _) = A :=
    closure_eq_of_dissipative_of_denseRange Gp Gf hle 1 one_pos hdiss hrange
  have hpmp_p : ∀ fg ∈ Gp, ∀ x, (∀ y, fg.1 y ≤ fg.1 x) → 0 ≤ fg.1 x → fg.2 x ≤ 0 :=
    fun fg hfg x hmax _ => hpmp fg hfg.1 x hmax
  have hdense : Dense (Prod.fst '' (Gp : Set (BoundedContinuousFunction (WFState d) ℝ ×
      BoundedContinuousFunction (WFState d) ℝ))) := by
    set e := ContinuousMap.linearIsometryBoundedOfCompact (WFState d) ℝ ℝ
    have hd0 := dense_poly_functions (d := d)
    have hd1 : Dense (e '' {f : C(WFState d, ℝ) | ∃ p : MvPolynomial (Fin d) ℝ,
        ∀ x : WFState d, f x = MvPolynomial.eval x.val p}) := by
      rw [dense_iff_closure_eq] at hd0 ⊢
      have := e.toHomeomorph.image_closure {f : C(WFState d, ℝ) | ∃ p : MvPolynomial (Fin d) ℝ,
        ∀ x : WFState d, f x = MvPolynomial.eval x.val p}
      simp only [LinearIsometryEquiv.coe_toHomeomorph] at this
      rw [← this, hd0, Set.image_univ_of_surjective e.surjective]
    refine hd1.mono ?_
    rintro _ ⟨f, ⟨p, hp⟩, rfl⟩
    obtain ⟨fg, hfg, hfg1⟩ := exists_graph_of_contDiff b hb _ (contDiff_eval_poly 2 p)
    refine ⟨fg, ⟨hfg, p, hfg1⟩, ?_⟩
    ext x; rw [hfg1]; exact (hp x).symm
  have hone : ((1 : BoundedContinuousFunction (WFState d) ℝ),
      (0 : BoundedContinuousFunction (WFState d) ℝ)) ∈ closure (Gp : Set _) := by
    apply subset_closure
    refine ⟨⟨fun _ => 1, contDiff_const, fun x => rfl, fun x => ?_⟩, MvPolynomial.C 1,
      fun x => by simp⟩
    rw [op_const]; rfl
  obtain ⟨T, hT, hpos, hcons, hgen⟩ := feller_bcf Gp hpmp_p hdense ⟨1, one_pos, hrange⟩ hone
  rw [hcl] at hgen
  refine ⟨?_, ⟨T, hT, hpos, hcons, hgen⟩, ?_⟩
  · intro f g₁ g₂ h₁ h₂
    exact tendsto_nhds_unique ((hgen f g₁).2 h₁) ((hgen f g₂).2 h₂)
  · rw [← hGp_set]; exact hcl
