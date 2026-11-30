-- Prove2me | Theorems.hex_1f.hex_ad.Thm_P2M_RH_PositivityTheory_Rg_Sw_AbsSt_mR_mul_000268d08fed38a7
-- name    : P2M_RH_PositivityTheory_Rg_Sw_AbsSt_mR_mul_000268d08fed38a7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:42:04.326025+00:00
-- url     : https://prove2.me/theorems/1fad6b43-877d-5bd4-96f7-3f6e0b81e27d
-- title:
--   P2 M RH Positivity Theory Rg Sw Abs St m R mul 000268d08fed38a7: P2 M RH Positivity Theory Rg Sw Abs St m R mul 000268d08fed38a7
-- statement:
--   The P2 M RH Positivity Theory Rg Sw Abs St m R mul 000268d08fed38a7 construction uses the P2 M RH Positivity Theory Rg Sw Abs St m R mul 000268d08fed38a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/SphericalSectionContinuousNeZero.lean#L70-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/SphericalSectionContinuousNeZero.lean#L70-L70

import Mathlib
import Definitions.hex_f9.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ThSphSt
import Definitions.hex_5c.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SphericalSectionContinuousNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw
variable {n : ℕ}

theorem P2M_RH_PositivityTheory_Rg_Sw_AbsSt_mR_mul_000268d08fed38a7 (g h : GR n) : mR (g * h) = mR g * mR h := by sorry

alias «PositivityTheory».«Rg».«Sw».«AbsSt».«mR_mul» := P2M_RH_PositivityTheory_Rg_Sw_AbsSt_mR_mul_000268d08fed38a7
