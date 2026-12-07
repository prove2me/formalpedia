-- Prove2me | Theorems.hex_07.hex_80.Thm_GlobalTheory_CompanionTheory_ThetaInj_norm_half_le_one
-- name    : GlobalTheory.CompanionTheory.ThetaInj.norm_half_le_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:31.393491+00:00
-- url     : https://prove2.me/theorems/078099b1-f641-5395-bda1-81aad45e3deb
-- title:
--   Theta Inj: norm half le one
-- statement:
--   The Theta Inj construction uses the norm half le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/HeisenbergCommutingOperatorScalar.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/HeisenbergCommutingOperatorScalar.lean#L32-L35

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_cc.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariantStatement
import Definitions.hex_2f.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissibleStatement
import Definitions.hex_f0.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_HeisenbergCommutingOperatorScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaInj

theorem GlobalTheory.CompanionTheory.ThetaInj.norm_half_le_one {z : ℂ} (h : ‖z‖ ≤ 1) : ‖(1 + z) / 2‖ ≤ 1 := by sorry
