-- Prove2me | solution 1 for GlobalTheory.BesselMapOne.smoothOnH_iff_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:58:57.914845+00:00
-- url     : https://prove2.me/submissions/78d0c48a-f88e-41f8-a27b-963393d29e8e

import Mathlib
import Definitions.hex_21.hex_77.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BesselFormsTrivialNeBot
import Definitions.hex_a5.hex_a9.Def_Formalism_PeriodIntegrals_BesselMapUniq
import Definitions.hex_6a.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_UnitaryOfBlockWMem
import Definitions.hex_61.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupSecondKindCoordinatesNearOne
import Definitions.hex_e8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKind
import Definitions.hex_a6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ContDiffOnIffLocalExtension
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Theorems.hex_dc.hex_d5.Thm_GlobalTheory_BesselMapOne_exists_ext_at
import Theorems.hex_13.hex_6c.Thm_GlobalTheory_BesselMapOne_contDiff_entries
import Theorems.hex_f9.hex_ba.Thm_GlobalTheory_SmVec_expProd_mem_UH
import Theorems.hex_42.hex_a6.Thm_GlobalTheory_UnitaryRetraction_contDiffOn_iff_local_extension


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology Filter
open scoped ContDiff
open GlobalTheory GlobalTheory.BesselMapOne
open Formalism.MainNotions.S Formalism.L2.Theta Formalism.QuantumDeterminants GlobalTheory.SmVec
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {J : Matrix (Fin n) (Fin n) ℂ}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.BesselMapOne
theorem _root_.solution (hH : Jᴴ = J) (h2 : J * J = 1) (hσ : IsURepOn (UH J) σ) (v : H) :
    PI.UpqRep.SmoothOnH J (fun g => σ g v) ↔ v ∈ smSub J σ := by
  have hJ : IsUnit J := IsUnit.of_mul_eq_one _ h2
  refine (GlobalTheory.UnitaryRetraction.contDiffOn_iff_local_extension hH h2 (fun g => σ g v)).symm.trans ⟨fun h k Xs hX => ?_,
    fun hv u hu => ?_⟩
  · exact h.comp_contDiff (contDiff_entries Xs) fun t => expProd_mem_UH hJ hX t
  · obtain ⟨F, hF, hE⟩ := exists_ext_at hH h2 hσ hv hu
    refine hF.contDiffWithinAt.congr_of_eventuallyEq ?_ (hE.self_of_nhds hu)
    filter_upwards [nhdsWithin_le_nhds hE, self_mem_nhdsWithin] with g q hg using q hg
end GlobalTheory.BesselMapOne
