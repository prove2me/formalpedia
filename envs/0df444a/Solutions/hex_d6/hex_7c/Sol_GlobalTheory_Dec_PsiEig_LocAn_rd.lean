-- Prove2me | solution 1 for GlobalTheory.Dec.PsiEig.LocAn.rd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:44:21.993928+00:00
-- url     : https://prove2.me/submissions/82a9ca1a-451e-4af9-beda-8311ad8f9c39

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_bd.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiCentreEigenfunctionDiscreteSeriesStatement
import Definitions.hex_38.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiRestrictionHolomorphicNearOneStatement
import Definitions.hex_55.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalyticStatement
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesCentreEigenfunctionsDiscreteSeries
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_18.hex_04.Thm_Formalism_REAL_right_derivative_extends

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory Matrix Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
noncomputable section
namespace GlobalTheory.Dec.PsiEig
variable {n : ℕ}
local notation "Mt" => Matrix (Fin n) (Fin n) ℂ
section Linfty
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Matrix.linftyOpNormedSpace
end Linfty
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
private theorem analyticAt_clm_apply {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {A : E → F →L[𝕜] G} {B : E → F} {x : E} (hA : AnalyticAt 𝕜 A x) (hB : AnalyticAt 𝕜 B x) :
    AnalyticAt 𝕜 (fun y => A y (B y)) x := by
  have h := (ContinuousLinearMap.apply 𝕜 G : F →L[𝕜] (F →L[𝕜] G) →L[𝕜] G).analyticAt_bilinear (B x, A x)
  have h2 : AnalyticAt 𝕜 (fun y => (B y, A y)) x := hB.prod hA
  exact AnalyticAt.comp (g := fun p : F × (F →L[𝕜] G) => (ContinuousLinearMap.apply 𝕜 G) p.1 p.2)
    (f := fun y => (B y, A y)) h h2
end GlobalTheory.Dec.PsiEig
end
end

set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.PsiEig
variable {n : ℕ}
local notation "Mt" => Matrix (Fin n) (Fin n) ℂ
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.Dec.PsiEig
namespace LocAn
theorem _root_.solution {ε : Fin n → Bool} {f : Mt → ℂ} (h : LocAn ε f) {X : Mt} (hX : inG ε X) :
    LocAn ε (Rd X f) := by
  intro g hg
  obtain ⟨F, hF, hev⟩ := h g hg
  obtain ⟨U, hU, hUo, hgU⟩ := mem_nhds_iff.1 (hF.eventually_analyticAt.and hev)
  have hCD : ContDiffOn ℝ ∞ F U := fun z hz => (hU hz).1.contDiffAt.contDiffWithinAt
  let L : Mt →ₗ[ℝ] Mt := LinearMap.mulRight ℝ X
  refine ⟨fun z => fderiv ℝ F z (z * X), ?_, ?_⟩
  · have h2 : AnalyticAt ℝ (fun z : Mt => z * X) g := (LinearMap.toContinuousLinearMap L).analyticAt g
    exact analyticAt_clm_apply (AnalyticAt.fderiv hF) h2
  · filter_upwards [hUo.mem_nhds hgU] with z hz hzJ
    exact Formalism.REAL.right_derivative_extends n ε f F U z X hUo hz hzJ hCD (fun w hw hwJ => (hU hw).2 hwJ) hX
end LocAn
end GlobalTheory.Dec.PsiEig
