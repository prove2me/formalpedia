-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaUnits.muU_finite_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:33:34.809988+00:00
-- url     : https://prove2.me/submissions/eecccdcd-61b3-4b72-809f-a75cd2596c99

import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_1b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitMeasureFiniteCompactSupport
import Theorems.hex_67.hex_5f.Thm_GlobalTheory_CompanionTheory_ThetaUnits_measurableSet_unQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaUnits
namespace GlobalTheory.CompanionTheory.ThetaUnits
theorem _root_.solution : ∀ Sv : Finset Pl, IsFiniteMeasure (muU Sv) ∧ (∀ᵐ u ∂(muU Sv), ∀ v : Sv, u v ∈ unQ v.1) ∧
    ∀ v : Pl, IsCompact (unQ v) := by
  intro Sv
  refine ⟨?_, ?_, isCompact_unQ⟩
  · unfold muU
    infer_instance
  · rw [ae_all_iff]
    intro v
    unfold muU
    exact (Measure.quasiMeasurePreserving_eval
      (fun w : Sv => (multHaar (Qv w.1)).restrict (unQ w.1)) v).ae
      (ae_restrict_mem (measurableSet_unQ v.1))
end GlobalTheory.CompanionTheory.ThetaUnits
