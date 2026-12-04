-- Prove2me | Theorems.hex_20.hex_7b.Thm_P2M_GlobalTheory_Vert_FiniteLenTwists_of_shortExact__44f255135406
-- name    : P2M_GlobalTheory_Vert_FiniteLenTwists_of_shortExact__44f255135406
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:33:18.919848+00:00
-- url     : https://prove2.me/theorems/207b7cfd-52a2-5130-be80-02e8c73b4943
-- title:
--   P2 M Global Theory Vert Finite Len Twists of short Exact  44f255135406: P2 M Global Theory Vert Finite Len Twists of short Exact  44f255135406
-- statement:
--   The P2 M Global Theory Vert Finite Len Twists of short Exact  44f255135406 construction uses the P2 M Global Theory Vert Finite Len Twists of short Exact  44f255135406 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToNatLengthEqRangeAddRange.lean#L224-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToNatLengthEqRangeAddRange.lean#L224-L226

import Mathlib
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Theorems.hex_75.hex_72.Thm_P2M_GlobalTheory_CechAcyclicMod_of_shortExact__4c4247d18efb
import Theorems.hex_a4.hex_fc.Thm_P2M_GlobalTheory_FiniteCohTwists_of_shortExact__0a08babb436d
import Theorems.hex_62.hex_28.Thm_P2M_GlobalTheory_FiniteCoh_of_shortExact__42012e889211

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.Twist GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Vert
variable {X Y : Scheme.{0}} (R : Type) [CommRing R] [Algebra R Γ(X, ⊤)]
variable {F G : X.Modules} {M N : LB X} {S : ShortComplex X.Modules}
variable {R}

theorem P2M_GlobalTheory_Vert_FiniteLenTwists_of_shortExact__44f255135406 (hS : S.ShortExact) (h₁ : FiniteLenTwists R S.X₁)
    (h₂ : FiniteLenTwists R S.X₂) : FiniteLenTwists R S.X₃ := by sorry

alias «GlobalTheory».«Vert».«FiniteLenTwists».«of_shortExact₃» := P2M_GlobalTheory_Vert_FiniteLenTwists_of_shortExact__44f255135406
