-- Prove2me | Theorems.hex_1e.hex_1e.Thm_P2M_GlobalTheory_VB_isVB_X__of_shortExact_437e02946332
-- name    : P2M_GlobalTheory_VB_isVB_X__of_shortExact_437e02946332
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:22:52.540415+00:00
-- url     : https://prove2.me/theorems/1e1e2a19-b4a0-5caf-bcb8-bbc9d57385eb
-- title:
--   P2 M Global Theory VB is VB X  of short Exact 437e02946332: P2 M Global Theory VB is VB X  of short Exact 437e02946332
-- statement:
--   The P2 M Global Theory VB is VB X  of short Exact 437e02946332 construction uses the P2 M Global Theory VB is VB X  of short Exact 437e02946332 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsFrameOfBijectiveStalk.lean#L135-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsFrameOfBijectiveStalk.lean#L135-L175

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM germ_resM)
open GlobalTheory.QCoh (appLinear appLinear_apply stalkLinear)
open GlobalTheory GlobalTheory.VB
open Ker

theorem P2M_GlobalTheory_VB_isVB_X__of_shortExact_437e02946332 : ∀ (X : Scheme.{0}) (S : ShortComplex X.Modules) (r s : ℕ),
    S.ShortExact → IsVB S.X₂ (r + s) → IsVB S.X₃ s → IsVB S.X₁ r := by sorry

alias «GlobalTheory».«VB».«isVB_X₁_of_shortExact» := P2M_GlobalTheory_VB_isVB_X__of_shortExact_437e02946332
