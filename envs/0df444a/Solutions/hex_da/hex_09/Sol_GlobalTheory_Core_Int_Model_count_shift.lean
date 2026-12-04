-- Prove2me | solution 1 for GlobalTheory.Core.Int.Model.count_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:09:12.125494+00:00
-- url     : https://prove2.me/submissions/1fa751eb-5011-481f-bbcb-bf08eeb0a5cb

import Mathlib
import Definitions.hex_21.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PerIntOnAmb
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_cc.hex_29.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowF
import Definitions.hex_b3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGapNonemptyAndRecordNonempty
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumeratorIdealOfAntiInvariantDivisor
import Definitions.hex_47.hex_80.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AdmissiblePeriodOfPeriodInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Int GlobalTheory.Core.Int.Model
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable (D : D7) (u : D.what₂.Word)
variable {D}
open Classical
namespace GlobalTheory.Core.Int.Model
theorem _root_.solution (S : Finset D.what₂.places.Pl) (n : D.what₂.places.Pl → ℤ) (w : D.what₂.places.Pl) :
    FractionalIdeal.count D.what₂.LL (D.plEq w)
      (∏ w ∈ S, ((D.plEq w).asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 D.what₂.LL)) D.what₂.LL) ^ (-(n w))) =
      if w ∈ S then - n w else 0 := by
  rw [FractionalIdeal.count_prod _ _ _ _
    (fun b _ => zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.2 (D.plEq b).ne_bot))]
  have h0 : ∀ b, b ≠ w → FractionalIdeal.count D.what₂.LL (D.plEq w)
      (((D.plEq b).asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 D.what₂.LL)) D.what₂.LL) ^ (-(n b))) = 0 := fun b hb => by
    rw [FractionalIdeal.count_zpow, FractionalIdeal.count_maximal_coprime _ _ (fun h => hb (D.plEq.injective h)), mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single w (fun b _ hb => h0 b hb) (fun h' => (h' h).elim), FractionalIdeal.count_zpow_self]
  · exact Finset.sum_eq_zero fun b hb => h0 b (fun e => h (e ▸ hb))
end GlobalTheory.Core.Int.Model
