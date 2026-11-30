-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.slopeEstimate_of_lemmaB_slopeLine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:27:51.493502+00:00
-- url     : https://prove2.me/submissions/3edc8f30-5066-413a-b29b-cb96f6af7835

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_72.hex_a6.Thm_Formalism_MainNotions_product_first_zeroth_parts_rank_line
import Theorems.hex_e5.hex_2e.Thm_Formalism_MainNotions_product_first_zeroth_parts_Rat0_of_IntAtT
import Theorems.hex_b8.hex_6b.Thm_Formalism_MainNotions_product_first_zeroth_parts_LemmaC_one
import Theorems.hex_60.hex_0e.Thm_Formalism_MainNotions_product_first_zeroth_parts_LemmaC_two
import Theorems.hex_37.hex_7c.Thm_P2M_Formalism_MainNotions_product_first_zeroth_parts_muMax_line__e81e7964baed
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}
variable (D u)
variable {D u}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (hS : HidaSetting D u) (W : FreeT D u) (hμ : SlopeLine D u) (hB : LemB D u) (h1 : Conclusion1 D u) :
    Conclusion2 D u := by
  obtain ⟨_, _, _, h4, _, _, _, _, h9⟩ := h1
  refine ⟨rank_line W, hμ, muMax_line' hS W, fun w hw hs v => ?_⟩
  have hR : Rat0 D u := Rat0_of_IntAtT w hw hs h4
  have ram : ∀ φ ∈ MramI D u 0, Uop D u 0 v φ ∈ MramI D u 0 ∧ Dop D u 0 v φ ∈ MramI D u 0 ∧
      Uop D u 0 v (Dop D u 0 v φ) = ((D.mem u).A.T : ℂ) ^ (D.R.N 0 - 1) • φ := fun φ hφ =>
    ⟨(h9 0 (Nat.zero_le _) v φ hφ).1, (h9 0 (Nat.zero_le _) v φ hφ).2.1, (h9 0 (Nat.zero_le _) v φ hφ).2.2.2.2.2⟩
  obtain ⟨hUB, hDS⟩ := h4 0 (Nat.zero_le _) w hw hs v
  refine ⟨fun hd => ?_, fun hb => ?_⟩
  · obtain ⟨a1, a2⟩ := (hB w hw hs v).1 hd
    exact ⟨a1, a2, LemmaC_one hR w hw v a1 hUB hDS ram⟩
  · obtain ⟨a1, a2⟩ := (hB w hw hs v).2 hb
    exact ⟨a1, a2, LemmaC_two hR w hw v _ hb a1 hUB hDS ram⟩
end Formalism.MainNotions.product_first_zeroth_parts
