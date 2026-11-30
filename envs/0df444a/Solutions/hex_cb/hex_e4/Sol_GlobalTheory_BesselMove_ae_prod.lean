-- Prove2me | solution 1 for GlobalTheory.BesselMove.ae_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:24:06.46304+00:00
-- url     : https://prove2.me/submissions/327c28bd-d52e-4a24-983e-c03b509bed56

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothMapsClosure
import Definitions.hex_8f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitaryGroupMatGroupUnimodular
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_aa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TorusNormaliserBessel
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.BesselMove
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace GlobalTheory.BesselMove
theorem _root_.solution {S T : Set (MM k r)} {μW μN : Measure (Mt k r)} (hW : PI.BesselPeriodGGP.IsHaarOn S μW)
    (hN : PI.BesselPeriodGGP.IsHaarOn T μN) :
    ∀ᵐ p ∂(μW.prod μN), Matrix.of p.1 ∈ S ∧ Matrix.of p.2 ∈ T := by
  haveI := hW.1
  haveI := hN.1
  have a : ∀ᵐ x ∂μW, Matrix.of x ∈ S := hW.2.2.1
  have b : ∀ᵐ x ∂μN, Matrix.of x ∈ T := hN.2.2.1
  exact (Measure.quasiMeasurePreserving_fst.ae a).and (Measure.quasiMeasurePreserving_snd.ae b)
end GlobalTheory.BesselMove
