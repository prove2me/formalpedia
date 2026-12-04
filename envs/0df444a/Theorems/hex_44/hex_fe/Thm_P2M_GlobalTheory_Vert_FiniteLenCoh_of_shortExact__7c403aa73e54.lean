-- Prove2me | Theorems.hex_44.hex_fe.Thm_P2M_GlobalTheory_Vert_FiniteLenCoh_of_shortExact__7c403aa73e54
-- name    : P2M_GlobalTheory_Vert_FiniteLenCoh_of_shortExact__7c403aa73e54
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:33:45.149207+00:00
-- url     : https://prove2.me/theorems/44fec4d9-7483-5b78-bfbe-eddbef63d66a
-- title:
--   P2 M Global Theory Vert Finite Len Coh of short Exact  7c403aa73e54: P2 M Global Theory Vert Finite Len Coh of short Exact  7c403aa73e54
-- statement:
--   The P2 M Global Theory Vert Finite Len Coh of short Exact  7c403aa73e54 construction uses the P2 M Global Theory Vert Finite Len Coh of short Exact  7c403aa73e54 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToNatLengthEqRangeAddRange.lean#L98-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToNatLengthEqRangeAddRange.lean#L98-L104

import Mathlib
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Theorems.hex_0f.hex_97.Thm_P2M_GlobalTheory_CechAcyclicMod_of_shortExact__0eaa99847438
import Theorems.hex_b8.hex_38.Thm_P2M_GlobalTheory_CechAcyclic_of_shortExact__4e69a7015507
import Theorems.hex_39.hex_21.Thm_P2M_GlobalTheory_FiniteCohTwists_of_shortExact__a233ad28afad
import Theorems.hex_a9.hex_71.Thm_P2M_GlobalTheory_FiniteCoh_of_shortExact__abb7b8eaa4ec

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
variable {F G : X.Modules} {S : ShortComplex X.Modules}
variable {R}
open GlobalTheory.Vert.FiniteLenCoh

theorem P2M_GlobalTheory_Vert_FiniteLenCoh_of_shortExact__7c403aa73e54 (hS : S.ShortExact) (h₁ : FiniteLenCoh R S.X₁) (h₃ : FiniteLenCoh R S.X₃) :
    FiniteLenCoh R S.X₂ := by sorry

alias «GlobalTheory».«Vert».«FiniteLenCoh».«of_shortExact₂» := P2M_GlobalTheory_Vert_FiniteLenCoh_of_shortExact__7c403aa73e54
