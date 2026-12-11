-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.point_source
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:19:07.505844+00:00
-- url     : https://prove2.me/submissions/ad97b41b-401a-4be2-b915-9da83c446d18

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_f1.hex_67.Def_SingularityLab_C2Context_Geometry_C2Spacetime
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.hex_f9.hex_9c.Def_SingularityLab_C2Context_Geometry_Minkowski
import Definitions.hex_14.hex_f8.Def_SingularityLab_C2Context_Geometry_Spacetime
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_30.hex_f5.Def_SingularityLab_C2ProofContext_Geometry_Along
import Definitions.hex_32.hex_68.Def_SingularityLab_C2ProofContext_Geometry_C2Along
import Definitions.hex_7d.hex_54.Def_SingularityLab_C2ProofContext_Geometry_C2AlongDefs
import Definitions.hex_68.hex_64.Def_SingularityLab_C2ProofContext_Geometry_C2AlongLocal
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.hex_e4.hex_04.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.hex_54.hex_6b.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.hex_c9.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.hex_99.hex_a3.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Theorems.hex_7d.hex_a2.Thm_SingularityLab_Geometry_FormAlg_null_dual
import Theorems.hex_44.hex_e1.Thm_SingularityLab_Geometry_LorentzMetricC2_compat_deriv
import Theorems.hex_8a.hex_23.Thm_SingularityLab_Geometry_LorentzMetricC2_riem_pair
import Theorems.hex_8e.hex_2d.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_matrixInit

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Geometry
end SingularityLab.Geometry
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.Geometry.FormAlg
end SingularityLab.Geometry.FormAlg
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian
namespace SingularityLab.Geometry.LorentzMetric
end SingularityLab.Geometry.LorentzMetric
namespace SingularityLab.Geometry.LorentzMetricC2
end SingularityLab.Geometry.LorentzMetricC2
namespace SingularityLab.Geometry.LorentzSpacetime
end SingularityLab.Geometry.LorentzSpacetime
namespace SingularityLab.Geometry.LorentzSpacetimeC2
end SingularityLab.Geometry.LorentzSpacetimeC2
namespace SingularityLab.Geometry.Minkowski
end SingularityLab.Geometry.Minkowski
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
namespace SingularityLab.Geometry.LorentzMetric.ChartMap
end SingularityLab.Geometry.LorentzMetric.ChartMap
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
namespace SingularityLab.Geometry.LorentzMetric.IsFocalTensor
end SingularityLab.Geometry.LorentzMetric.IsFocalTensor
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesic
end SingularityLab.Geometry.LorentzMetric.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
end SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
namespace SingularityLab.Geometry.LorentzMetric.IsJacobiField
end SingularityLab.Geometry.LorentzMetric.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetric.IsNullFrame
end SingularityLab.Geometry.LorentzMetric.IsNullFrame
namespace SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
end SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
namespace SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
end SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
end SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetricC2.mk
end SingularityLab.Geometry.LorentzMetricC2.mk
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.JacobiAt
end SingularityLab.Geometry.LorentzSpacetime.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetime.ParallelAt
end SingularityLab.Geometry.LorentzSpacetime.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
end SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
end SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
end SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.mk
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk

section




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]



namespace HasMDerivAt

variable {A B : ℝ → Matrix n n ℝ} {A' B' : Matrix n n ℝ} {t : ℝ}







private theorem sub (hA : HasMDerivAt A A' t) (hB : HasMDerivAt B B' t) :
    HasMDerivAt (fun s => A s - B s) (A' - B') t := fun i j => by
  exact (hA i j).fun_sub (hB i j)



private theorem mul (hA : HasMDerivAt A A' t) (hB : HasMDerivAt B B' t) :
    HasMDerivAt (fun s => A s * B s) (A' * B t + A t * B') t := fun i j => by
  simp only [Matrix.mul_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => by
    convert (hA i k).fun_mul (hB k j) using 1

private theorem transpose (hA : HasMDerivAt A A' t) : HasMDerivAt (fun s => (A s)ᵀ) A'ᵀ t :=
  fun i j => hA j i

















end HasMDerivAt

end SingularityLab.MatrixODE

end

section




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology

variable {d : ℕ}













variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ}

private theorem _root_.SingularityLab.MatrixODE.HasMDerivAt.congr_deriv {n : Type*} [Fintype n]
    [DecidableEq n] {A : ℝ → Matrix n n ℝ} {X Y : Matrix n n ℝ} (h : HasMDerivAt A X t)
    (e : X = Y) : HasMDerivAt A Y t := e ▸ h





/-- The Wronskian has zero derivative when `K` is symmetric. -/
private theorem wronskian_hasMDerivAt (hA : HasMDerivAt A (P t) t) (hP : HasMDerivAt P (-(K t * A t)) t)
    (hK : (K t)ᵀ = K t) :
    HasMDerivAt (fun s => wronskian (A s) (P s)) 0 t := by
  have h := (hA.transpose.mul hP).sub (hP.transpose.mul hA)
  refine h.congr_deriv ?_
  simp only [Matrix.transpose_neg, Matrix.transpose_mul, hK, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]
  abel

/-- **Wronskian conservation** on an open connected parameter set. -/
private theorem wronskian_const {S : Set ℝ} (hSo : IsOpen S) (hSc : IsPreconnected S)
    (hA : ∀ t ∈ S, HasMDerivAt A (P t) t) (hP : ∀ t ∈ S, HasMDerivAt P (-(K t * A t)) t)
    (hK : ∀ t ∈ S, (K t)ᵀ = K t) {s u : ℝ} (hs : s ∈ S) (hu : u ∈ S) :
    wronskian (A s) (P s) = wronskian (A u) (P u) := by
  ext i j
  have hd : ∀ r ∈ S, HasDerivAt (fun r => wronskian (A r) (P r) i j) 0 r := fun r hr => by
    simpa using wronskian_hasMDerivAt (hA r hr) (hP r hr) (hK r hr) i j
  exact hSo.is_const_of_deriv_eq_zero hSc
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) hs hu

















end SingularityLab.MatrixODE

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]



namespace LorentzMetricC2

variable [FiniteDimensional ℝ E] (M : LorentzMetricC2 E)









@[simp] private theorem riemOp_apply (x v w u : E) : M.riemOp x v w u = M.riem x u v w := rfl









end LorentzMetricC2



end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E)

/-- **Product rule along a curve** (metric compatibility). -/
private theorem hasDerivAt_g_along {γ V W : ℝ → E} {t : ℝ} (hγU : γ t ∈ M.U)
    (hγ : DifferentiableAt ℝ γ t) (hV : DifferentiableAt ℝ V t) (hW : DifferentiableAt ℝ W t) :
    HasDerivAt (fun s => M.g (γ s) (V s) (W s))
      (M.g (γ t) (M.covD γ V t) (W t) + M.g (γ t) (V t) (M.covD γ W t)) t := by
  have hg : HasDerivAt (fun s => M.g (γ s)) (fderiv ℝ M.g (γ t) (deriv γ t)) t :=
    (M.differentiableAt_g hγU).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  have h := (hg.clm_apply hV.hasDerivAt).clm_apply hW.hasDerivAt
  refine h.congr_deriv ?_
  simp only [covD, map_add, _root_.add_apply]
  rw [M.compat hγU]
  ring



variable {M}





variable (M)







variable {M}







variable (M)



end LorentzMetricC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section DualFrame

variable {B : E →L[ℝ] E →L[ℝ] ℝ} {m : ℕ} {b b' : Fin (m + 1) → E}





private theorem dualBasis_apply (hdual : ∀ a c, B (b' a) (b c) = if a = c then 1 else 0)
    (hdim : Module.finrank ℝ E = m + 1) (a : Fin (m + 1)) : dualBasis hdual hdim a = b a := by
  simp [dualBasis]

private theorem dual_repr (hdual : ∀ a c, B (b' a) (b c) = if a = c then 1 else 0)
    (hdim : Module.finrank ℝ E = m + 1) (v : E) (a : Fin (m + 1)) :
    (dualBasis hdual hdim).repr v a = B (b' a) v := by
  conv_rhs => rw [← (dualBasis hdual hdim).sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, dualBasis_apply, hdual, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Expansion in a frame with dual frame. -/
private theorem dual_expand (hdual : ∀ a c, B (b' a) (b c) = if a = c then 1 else 0)
    (hdim : Module.finrank ℝ E = m + 1) (v : E) : v = ∑ a, B (b' a) v • b a := by
  conv_lhs => rw [← (dualBasis hdual hdim).sum_repr v]
  simp only [dual_repr, dualBasis_apply]



end DualFrame

namespace LorentzMetric

variable (M : LorentzMetric E) {d : ℕ}

section Pointwise

variable {x T k l : E} {e : Fin d → E}

















end Pointwise





























end LorentzMetric

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric



end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]











variable [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

























private theorem rep_chartAt {γ : ℝ → X} {V : ℝ → E} {t : ℝ} :
    rep (chartAt E (γ t)) γ V t = V t := by
  simp [rep, trD_self (mem_chart_source E (γ t))]



























namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)







































end LorentzSpacetime

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}



private theorem riem_antisymm (u v w : E) : M.riem x u v w = -M.riem x v u w := by
  simp only [riem]
  abel

private theorem riem_self (u w : E) : M.riem x u u w = 0 := by
  simp only [riem]
  abel







/-- **Metric antisymmetry**: `g(R(u,v)w,z) + g(w,R(u,v)z) = 0`. -/
private theorem g_riem_antisymm (hx : x ∈ M.U) (u v w z : E) :
    M.g x (M.riem x u v w) z + M.g x w (M.riem x u v z) = 0 := by
  have hsym : fderiv ℝ (fderiv ℝ M.g) x u v w z = fderiv ℝ (fderiv ℝ M.g) x v u w z := by
    rw [(M.contDiffAt_g hx).isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) u v]
  have cduv := M.compat_deriv hx u v w z
  have cdvu := M.compat_deriv hx v u w z
  have c1 := M.compat hx u (M.Γ x v w) z
  have c2 := M.compat hx u w (M.Γ x v z)
  have c3 := M.compat hx v (M.Γ x u w) z
  have c4 := M.compat hx v w (M.Γ x u z)
  simp only [riem, map_add, map_sub, _root_.add_apply, _root_.sub_apply]
  linear_combination (-1 : ℝ) * cduv + cdvu + hsym - c1 - c2 + c3 + c4





/-- `R(Σ c_j v_j, T) T = Σ c_j R(v_j, T) T`. -/
private theorem riem_sum (x T : E) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → E) :
    M.riem x (∑ j ∈ s, c j • v j) T T = ∑ j ∈ s, c j • M.riem x (v j) T T := by
  have h := map_sum (M.riemOp x T T) (fun j => c j • v j) s
  simp only [riemOp_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 := (M.riemOp x T T).map_smul (c j) (v j)
  simp only [riemOp_apply] at h2
  exact h2















variable {M}



















variable (M)









end LorentzMetricC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2



end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)







/-- **Representative independence of the pairing.** -/
private theorem gA_chart {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    S.gA γ V W t = (S.metric e he).g (e (γ t)) (rep e γ V t) (rep e γ W t) :=
  S.g_trD (chart_mem_atlas E (γ t)) he (mem_chart_source E (γ t)) ht (V t) (W t)







/-- The pairing along `γ` near `t`, written in one fixed chart. -/
private theorem gA_eventuallyEq {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (hγ : ContinuousAt γ t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    S.gA γ V W =ᶠ[𝓝 t] fun s => (S.metric e he).g (e (γ s)) (rep e γ V s) (rep e γ W s) := by
  filter_upwards [eventually_mem_source hγ ht] with s hs
  exact S.gA_chart he hs





/-- **Product rule along `γ`**: `(g(V,W))' = g(D_tV,W) + g(V,D_tW)`. -/
private theorem hasDerivAt_gA {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (hγ : CurveDiffAt (E := E) γ t)
    (hV : AlongDiffAt γ V t) (hW : AlongDiffAt γ W t) :
    HasDerivAt (S.gA γ V W) (S.gA γ (S.covDA γ V) W t + S.gA γ V (S.covDA γ W) t) t := by
  have hc : chartAt E (γ t) ∈ atlas E X := chart_mem_atlas E (γ t)
  have htc : γ t ∈ (chartAt E (γ t)).source := mem_chart_source E (γ t)
  have h := (S.metric _ hc).hasDerivAt_g_along (γ := fun s => chartAt E (γ t) (γ s))
    (S.metric_mem_U hc htc) hγ.2 hV hW
  have h' := h.congr_of_eventuallyEq (S.gA_eventuallyEq hγ.1 hc htc)
  rw [rep_chartAt, rep_chartAt] at h'
  exact h'































































end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace FormAlg

variable {b : E →L[ℝ] E →L[ℝ] ℝ} {d : ℕ}







variable {T k l : E} {e : Fin d → E}

/-- Duality relations of a timelike orthonormal frame `(T, e)` (dual frame `(−T, e)`). -/
private theorem timelike_dual (hs : IsSymmForm b) (hT : b T T = -1) (hTe : ∀ i, b T (e i) = 0)
    (hee : ∀ i j, b (e i) (e j) = if i = j then 1 else 0) :
    ∀ a c : Fin (d + 1), b ((Fin.cons (-T) e : Fin (d + 1) → E) a)
      ((Fin.cons T e : Fin (d + 1) → E) c) = if a = c then 1 else 0 := by
  have hz : ∀ j : Fin d, ((0 : Fin (d + 1)) = j.succ) = False := fun j =>
    eq_false (Fin.succ_ne_zero j).symm
  have hz' : ∀ j : Fin d, (j.succ = (0 : Fin (d + 1))) = False := fun j =>
    eq_false (Fin.succ_ne_zero j)
  intro a c
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) c
  · simp [hT]
  · simp [hTe, hz]
  · simp [hs (e i) T, hTe, hz']
  · simp [hee, Fin.succ_inj]

/-- Expansion of a vector orthogonal to a unit timelike `T`. -/
private theorem timelike_expand (hs : IsSymmForm b) (hT : b T T = -1) (hTe : ∀ i, b T (e i) = 0)
    (hee : ∀ i j, b (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = d + 1) {v : E} (hv : b T v = 0) :
    v = ∑ i, b (e i) v • e i := by
  have h := dual_expand (timelike_dual hs hT hTe hee) hdim v
  rw [Fin.sum_univ_succ] at h
  simpa [hv] using h



/-- Expansion of a vector orthogonal to the null `k` of a null frame `(k, l, e)`. -/
private theorem null_expand (hs : IsSymmForm b) (hk : b k k = 0) (hl : b l l = 0)
    (hkl : b k l = -1) (hke : ∀ i, b k (e i) = 0) (hle : ∀ i, b l (e i) = 0)
    (hee : ∀ i j, b (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = d + 1 + 1) {v : E} (hv : b k v = 0) :
    v = -b l v • k + ∑ i, b (e i) v • e i := by
  have h := dual_expand (null_dual hs hk hl hkl hke hle hee) hdim v
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
  simpa [hv, neg_smul] using h

end FormAlg

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {d : ℕ} {x T k l : E} {e : Fin d → E}

private theorem isSymmForm_g (hx : x ∈ M.U) : IsSymmForm (M.g x) := (M.lorentz x hx).1





/-- Symmetry of the tidal form `g(u, R(v,T)T) = g(v, R(u,T)T)` (pair symmetry + antisymmetries). -/
private theorem tidal_form_symm (hx : x ∈ M.U) (u v T : E) :
    M.g x u (M.riem x v T T) = M.g x v (M.riem x u T T) := by
  have h3 := M.g_riem_antisymm hx T u v T
  have h4 : M.riem x T u T = -M.riem x u T T := M.riem_antisymm T u T
  rw [h4, map_neg] at h3
  rw [M.symm hx u, M.riem_pair hx v T T u]
  linarith

end LorentzMetricC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {d : ℕ} {x T k l : E} {e : Fin d → E}

/-- Frame expansion of the tidal term for `v ⊥ T` (timelike). -/
private theorem tidal_expand_timelike (hx : x ∈ M.U) (hT : M.g x T T = -1)
    (hTe : ∀ i, M.g x T (e i) = 0) (hee : ∀ i j, M.g x (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = d + 1) {v : E} (hv : M.g x T v = 0) (w : E) :
    M.g x w (M.riem x v T T) = ∑ k, M.g x (e k) v * M.g x w (M.riem x (e k) T T) := by
  conv_lhs => rw [FormAlg.timelike_expand (M.isSymmForm_g hx) hT hTe hee hdim hv, M.riem_sum]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- Frame expansion of the tidal term for `v ⊥ k` (null screen; tangential part drops out). -/
private theorem tidal_expand_null (hx : x ∈ M.U) (hk : M.g x k k = 0) (hl : M.g x l l = 0)
    (hkl : M.g x k l = -1) (hke : ∀ i, M.g x k (e i) = 0) (hle : ∀ i, M.g x l (e i) = 0)
    (hee : ∀ i j, M.g x (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = d + 1 + 1) {v : E} (hv : M.g x k v = 0) (w : E) :
    M.g x w (M.riem x v k k) = ∑ i, M.g x (e i) v * M.g x w (M.riem x (e i) k k) := by
  conv_lhs => rw [FormAlg.null_expand (M.isSymmForm_g hx) hk hl hkl hke hle hee hdim hv]
  have hkk : M.riem x k k k = 0 := M.riem_self _ _
  have hadd := (M.riemOp x k k).map_add (-M.g x l v • k) (∑ i, M.g x (e i) v • e i)
  simp only [riemOp_apply, map_smul, hkk, smul_zero, zero_add] at hadd
  rw [hadd, M.riem_sum]
  simp only [map_sum, map_smul, smul_eq_mul]

end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {d : ℕ}













/-- `K` is symmetric (pair symmetry of the same `C²` curvature), at every parameter. -/
private theorem tidalA_symm (γ : ℝ → X) (e : Fin d → ℝ → E) (t : ℝ) :
    (S.tidalA γ e t).transpose = S.tidalA γ e t := by
  ext i j
  simp only [Matrix.transpose_apply, tidalA, gA, riemA]
  exact (S.met (γ t)).tidal_form_symm (S.met_mem_U (γ t)) _ _ _









/-- **`A' = P`** along a space-time geodesic (product rule; parallel frame). -/
private theorem hasMDerivAt_jacobiMatA {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {e J : Fin d → ℝ → E} (he : ∀ i, S.IsParallelAlong γ (e i) I)
    (hJ : ∀ j, ∀ t ∈ I, AlongDiffAt γ (J j) t) {t : ℝ} (ht : t ∈ I) :
    MatrixODE.HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t := by
  intro i j
  have h := S.hasDerivAt_gA (hγ.curveDiffAt S ht) (he i t ht).1 (hJ j t ht)
  rw [show S.gA γ (S.covDA γ (e i)) (J j) t = 0 by simp [gA, (he i t ht).2], zero_add] at h
  exact h

/-- The derivative of `P_ij` is `−g(e_i, R(J_j,γ')γ')`. -/
private theorem hasDerivAt_jacobiMatA'_entry {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {e J : Fin d → ℝ → E} (he : ∀ i, S.IsParallelAlong γ (e i) I)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) {t : ℝ} (ht : t ∈ I) (i j : Fin d) :
    HasDerivAt (fun s => S.jacobiMatA' γ e J s i j)
      (-(S.met (γ t)).g (chartAt E (γ t) (γ t)) (e i t)
        ((S.met (γ t)).riem (chartAt E (γ t) (γ t)) (J j t) (vel γ t) (vel γ t))) t := by
  have h := S.hasDerivAt_gA (hγ.curveDiffAt S ht) (he i t ht).1 (hJ j t ht).1.2
  rw [show S.gA γ (S.covDA γ (e i)) (S.covDA γ (J j)) t = 0 by simp [gA, (he i t ht).2],
    zero_add] at h
  refine h.congr_deriv ?_
  have heq := eq_neg_of_add_eq_zero_left (hJ j t ht).2
  simp only [gA, heq, map_neg, riemA]

/-- **`P' = −KA`**, timelike branch. -/
private theorem hasMDerivAt_jacobiMatA'_timelike {γ : ℝ → X} {I : Set ℝ} {e J : Fin d → ℝ → E}
    (hF : S.IsTimelikeFrameAlong γ e I) (hdim : Module.finrank ℝ E = d + 1)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) (hperp : ∀ j, ∀ t ∈ I, S.gA γ (vel γ) (J j) t = 0)
    {t : ℝ} (ht : t ∈ I) :
    MatrixODE.HasMDerivAt (S.jacobiMatA' γ e J) (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t := by
  intro i j
  refine (S.hasDerivAt_jacobiMatA'_entry hF.geod hF.parallel hJ ht i j).congr_deriv ?_
  rw [(S.met (γ t)).tidal_expand_timelike (S.met_mem_U (γ t)) (hF.unit t ht) (hF.perp t ht)
    (hF.orthonormal t ht) hdim (hperp j t ht)]
  simp only [Matrix.neg_apply, Matrix.mul_apply, tidalA, jacobiMatA, gA, riemA]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **`P' = −KA`**, null screen branch. -/
private theorem hasMDerivAt_jacobiMatA'_null {γ : ℝ → X} {I : Set ℝ} {l : ℝ → E} {e J : Fin d → ℝ → E}
    (hF : S.IsNullFrameAlong γ l e I) (hdim : Module.finrank ℝ E = d + 1 + 1)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) (hperp : ∀ j, ∀ t ∈ I, S.gA γ (vel γ) (J j) t = 0)
    {t : ℝ} (ht : t ∈ I) :
    MatrixODE.HasMDerivAt (S.jacobiMatA' γ e J) (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t := by
  intro i j
  refine (S.hasDerivAt_jacobiMatA'_entry hF.geod hF.parallel hJ ht i j).congr_deriv ?_
  rw [(S.met (γ t)).tidal_expand_null (S.met_mem_U (γ t)) (hF.null t ht) (hF.null_l t ht)
    (hF.cross t ht) (hF.perp_k t ht) (hF.perp_l t ht) (hF.orthonormal t ht) hdim (hperp j t ht)]
  simp only [Matrix.neg_apply, Matrix.mul_apply, tidalA, jacobiMatA, gA, riemA]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _





/-- Point-source normal data `A(t₀) = 0`, `P(t₀) = 1`: actual Jacobi columns with `J_j(t₀) = 0`,
`D_tJ_j(t₀) = e_j(t₀)`. -/
private theorem pointSource {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {e : Fin d → ℝ → E}
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hperp : ∀ i, S.gA γ (vel γ) (e i) t₀ = 0)
    (hon : ∀ i j, S.gA γ (e i) (e j) t₀ = if i = j then 1 else 0) :
    ∃ J : Fin d → ℝ → E, (∀ j, S.IsJacobiAlong γ (J j) I) ∧
      (∀ j, ∀ t ∈ I, S.gA γ (vel γ) (J j) t = 0 ∧ S.gA γ (vel γ) (S.covDA γ (J j)) t = 0) ∧
      (∀ j, J j t₀ = 0) ∧ (∀ j, S.covDA γ (J j) t₀ = e j t₀) ∧
      S.jacobiMatA γ e J t₀ = 0 ∧ S.jacobiMatA' γ e J t₀ = 1 := by
  obtain ⟨J, hJ, hp, hA, hP, hA0, hP0⟩ := S.matrixInit hγ ht₀ hperp hon 0 1
  refine ⟨J, hJ, hp, fun j => by simp [hA j], fun j => ?_, hA0, hP0⟩
  rw [hP j]
  simp [Matrix.one_apply]

/-- Vanishing Wronskian on the whole interval for point-source data. -/
private theorem wronskian_zero {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {e J : Fin d → ℝ → E} {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hA : ∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t)
    (hP : ∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA' γ e J)
      (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t)
    (hA0 : S.jacobiMatA γ e J t₀ = 0) (hP0 : S.jacobiMatA' γ e J t₀ = 1) {t : ℝ} (ht : t ∈ I) :
    MatrixODE.wronskian (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t) = 0 := by
  rw [MatrixODE.wronskian_const hγ.1 hγ.2.1 hA hP (fun s _ => S.tidalA_symm γ e s) ht ht₀,
    hA0, hP0]
  simp [MatrixODE.wronskian]

end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

section Chart

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]





end Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)





















/-- §4.4 point-source data (timelike and null), with the full matrix-ODE data on `I`. -/
private theorem __p2m_sourceProof_9616523b71c2cb3d :
    (∀ (d : ℕ), Module.finrank ℝ E = d + 1 → ∀ (γ : ℝ → X) (I : Set ℝ) (e : Fin d → ℝ → E),
      S.IsTimelikeFrameAlong γ e I → ∀ t₀ ∈ I,
        ∃ J : Fin d → ℝ → E, (∀ j, S.IsJacobiAlong γ (J j) I) ∧ (∀ j, J j t₀ = 0) ∧
          (∀ j, S.covDA γ (J j) t₀ = e j t₀) ∧
          S.jacobiMatA γ e J t₀ = 0 ∧ S.jacobiMatA' γ e J t₀ = 1 ∧
          (∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t) ∧
          (∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA' γ e J)
            (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t) ∧
          (∀ t ∈ I, (S.tidalA γ e t).transpose = S.tidalA γ e t) ∧
          (∀ t ∈ I, MatrixODE.wronskian (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t) = 0)) ∧
    (∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 → ∀ (γ : ℝ → X) (I : Set ℝ) (l : ℝ → E)
      (e : Fin d → ℝ → E), S.IsNullFrameAlong γ l e I → ∀ t₀ ∈ I,
        ∃ J : Fin d → ℝ → E, (∀ j, S.IsJacobiAlong γ (J j) I) ∧ (∀ j, J j t₀ = 0) ∧
          (∀ j, S.covDA γ (J j) t₀ = e j t₀) ∧
          S.jacobiMatA γ e J t₀ = 0 ∧ S.jacobiMatA' γ e J t₀ = 1 ∧
          (∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t) ∧
          (∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA' γ e J)
            (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t) ∧
          (∀ t ∈ I, (S.tidalA γ e t).transpose = S.tidalA γ e t) ∧
          (∀ t ∈ I, MatrixODE.wronskian (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t) = 0)) := by
  refine ⟨fun d hdim γ I e hF t₀ ht₀ => ?_, fun d hdim γ I l e hF t₀ ht₀ => ?_⟩
  · obtain ⟨J, hJ, hp, hJ0, hP0, hA0, hP0'⟩ :=
      S.pointSource hF.geod ht₀ (hF.perp t₀ ht₀) (hF.orthonormal t₀ ht₀)
    have hA : ∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t :=
      fun t ht => S.hasMDerivAt_jacobiMatA hF.geod hF.parallel (fun j t ht => (hJ j t ht).1.1) ht
    have hP : ∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA' γ e J)
        (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t := fun t ht =>
      S.hasMDerivAt_jacobiMatA'_timelike hF hdim hJ (fun j t ht => (hp j t ht).1) ht
    exact ⟨J, hJ, hJ0, hP0, hA0, hP0', hA, hP, fun t _ => S.tidalA_symm γ e t,
      fun t ht => S.wronskian_zero hF.geod ht₀ hA hP hA0 hP0' ht⟩
  · obtain ⟨J, hJ, hp, hJ0, hP0, hA0, hP0'⟩ :=
      S.pointSource hF.geod ht₀ (hF.perp_k t₀ ht₀) (hF.orthonormal t₀ ht₀)
    have hA : ∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t :=
      fun t ht => S.hasMDerivAt_jacobiMatA hF.geod hF.parallel (fun j t ht => (hJ j t ht).1.1) ht
    have hP : ∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA' γ e J)
        (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t := fun t ht =>
      S.hasMDerivAt_jacobiMatA'_null hF hdim hJ (fun j t ht => (hp j t ht).1) ht
    exact ⟨J, hJ, hJ0, hP0, hA0, hP0', hA, hP, fun t _ => S.tidalA_symm γ e t,
      fun t ht => S.wronskian_zero hF.geod ht₀ hA hP hA0 hP0' ht⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_9616523b71c2cb3d) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_9616523b71c2cb3d
