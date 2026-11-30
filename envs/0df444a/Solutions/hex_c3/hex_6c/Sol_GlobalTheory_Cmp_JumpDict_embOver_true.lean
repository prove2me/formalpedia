-- Prove2me | solution 1 for GlobalTheory.Cmp.JumpDict.embOver_true
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:17:30.373673+00:00
-- url     : https://prove2.me/submissions/0fe0314a-75d7-40bc-9909-94063e10d108

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_67.hex_de.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_WeightDictionaryLifting
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_JumpDictionary
import Definitions.hex_ed.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SecondTwistSmallIffExactlyAtAndFinClause
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Theorems.hex_d5.hex_4e.Thm_Formalism_FrobeniusOrbits_conjE_apply
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cmp GlobalTheory.Cmp.JumpDict
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.Cmp.SmallJumps
variable (D : D7)
namespace GlobalTheory.Cmp.JumpDict
theorem _root_.solution (ρ : D.what₂.Tau) :
    JumpDictionary.embOver D ρ true = (starRingEnd ℂ).comp (WeightDictionaryLifting.embOf D ρ) :=
  RingHom.ext fun x => D.host.conjE_apply (WeightDictionaryLifting.embOf D ρ) x
end GlobalTheory.Cmp.JumpDict
