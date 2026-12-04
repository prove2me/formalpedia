-- Prove2me | solution 1 for Formalism.IndefR.Seed.FrmC.raw_line_self_pairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:47:50.375729+00:00
-- url     : https://prove2.me/submissions/0ff7b121-f703-4f2a-8825-0ff53a9a514b

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Theorems.hex_b8.hex_b0.Thm_Formalism_IndefR_Seed_FrmC_diag_sv
import Theorems.hex_8f.hex_18.Thm_Formalism_IndefR_Seed_FrmC_sign_at_line_index
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi
open IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.FrmC
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable (n a c : ℕ) (neg : Fin n → Bool) (hn : n = a + c) (hneg : ∀ x : Fin n, neg x = decide (a + c / 2 ≤ (x : ℕ)))
include hn hneg
namespace Formalism.IndefR.Seed.FrmC
theorem _root_.solution (hc : c % 2 = 1) (pz : E) (T : ℕ) (hpz : star pz * pz = (T : E)) :
    Examples₂.diagForm n neg (rawZ n a c pz) (rawZ n a c pz) = -(T : E) := by
  have hz : ixZ a c < n := by unfold ixZ; omega
  rw [rawZ, diag_sv, dif_pos ⟨rfl, hz⟩, sign_at_line_index n a c neg hn hneg hz, ← hpz]
  ring
end Formalism.IndefR.Seed.FrmC
