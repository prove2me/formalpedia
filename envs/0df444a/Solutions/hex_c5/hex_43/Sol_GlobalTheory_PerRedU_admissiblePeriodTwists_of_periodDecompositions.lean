-- Prove2me | solution 1 for GlobalTheory.PerRedU.admissiblePeriodTwists_of_periodDecompositions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:13:25.666489+00:00
-- url     : https://prove2.me/submissions/0b83404f-6e59-4238-a7bb-815d8b40bc49

import Mathlib
import Definitions.hex_92.hex_96.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AdmPerTw
import Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AdmPtTw
import Definitions.hex_60.hex_35.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleAtGeneratorPlaces
import Definitions.hex_49.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissiblePeriodTwistsReductionPlaceTuples
import Theorems.hex_be.hex_41.Thm_GlobalTheory_PerRedU_perTwAt_of_perDecTw
import Theorems.hex_7d.hex_d6.Thm_GlobalTheory_PerRedU_exists_muAt_of_usedT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField
open GlobalTheory GlobalTheory.PerRedU
namespace GlobalTheory.PerRedU
theorem _root_.solution {D : D7} {Dx : DivX D} {T : TwForms D}
    (h : ∀ u μ, μ ≠ D.what₂.mu0 → (∃ w, μ = D.what₂.muAt w) → Formalism.MainNotions.RT.PeriodPointConditions.PerDecTw D Dx T u μ) :
    Formalism.L2.G.Adm2InU.TwistedPeriodAdmissible D Dx T :=
  fun hD u μ hU hμ => perTwAt_of_perDecTw hD (h u μ hμ (exists_muAt_of_usedT hU hμ))
end GlobalTheory.PerRedU
