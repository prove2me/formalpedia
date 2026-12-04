-- Prove2me | solution 1 for CompanionTheory.D.Upq.Coef.dLR_cf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:40:06.502175+00:00
-- url     : https://prove2.me/submissions/1616c6cb-949c-4c55-9600-02a82ea1ecbc

import Mathlib
import Definitions.hex_16.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGCut
import Definitions.hex_16.hex_c7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmuFacts
import Definitions.hex_49.hex_ae.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormBallVolumes
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_6e.hex_1e.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_UniformCoefficientBounds_CoefBoundUniform
import Definitions.hex_69.hex_45.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_UniformCoefficientBounds_CoefCC
import Theorems.hex_44.hex_55.Thm_CompanionTheory_D_Upq_Coef_rw_cf
import Theorems.hex_49.hex_93.Thm_CompanionTheory_D_Upq_Coef_lw_cf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set
open scoped ContDiff InnerProductSpace ENNReal
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.Coef
open CompanionTheory.D.Upq.Sm Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Formalism.FourierDecayAlt.P.CutBP.Jmu Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [NormedSpace ℂ E] {G : Set (B.Mat k r)} {σ : B.Mat k r → (H →L[ℂ] H)}
namespace CompanionTheory.D.Upq.Coef
theorem _root_.solution (h : RepOn G σ) (hiso : ∀ g ∈ G, ∀ v, ‖σ g v‖ = ‖v‖) (x₀ : E) {a b : H}
    (ha : IsSm G σ a) (hb : IsSm G σ b) {u v : List (B.Mat k r)} (hu : LieW G u) (hv : LieW G v)
    {g : B.Mat k r} (hg : g ∈ G) :
    B.dLR u v (cf σ x₀ a b) g = cf σ x₀ (dsW σ u a) (dsW σ v b) g :=
  lw_cf h hiso x₀ ha _ (rw_cf h x₀ a hb hv) hu g hg
end CompanionTheory.D.Upq.Coef
