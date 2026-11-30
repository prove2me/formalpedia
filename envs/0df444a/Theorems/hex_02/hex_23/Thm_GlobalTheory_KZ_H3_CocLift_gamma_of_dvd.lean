-- Prove2me | Theorems.hex_02.hex_23.Thm_GlobalTheory_KZ_H3_CocLift_gamma_of_dvd
-- name    : GlobalTheory.KZ.H3.CocLift.gamma_of_dvd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:57:37.916484+00:00
-- url     : https://prove2.me/theorems/02234086-f95c-4f83-850f-de6494f44ead
-- title:
--   Coc Lift: gamma of dvd
-- statement:
--   The Coc Lift construction uses the gamma of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPadicCocycleOfCompatiblePolyFamily.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPadicCocycleOfCompatiblePolyFamily.lean#L14-L22

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_dd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwoVarPolySubstMatrixBasicLaws
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHomogeneousPolyCocycleEqOnCongruenceStatement
import Definitions.hex_ba.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HomogeneousPolyCocycleDiffCoboundaryOfEqOnStatement
import Definitions.hex_d6.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HomogeneousLiftCompatible
import Definitions.hex_b8.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPadicCocycleOfCompatiblePolyFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.H3 GlobalTheory.KZ.H3.CocLift
open MvPolynomial CongruenceSubgroup

theorem GlobalTheory.KZ.H3.CocLift.gamma_of_dvd {a b : ℕ} (h : a ∣ b) {δ : SL(2, ℤ)} (hδ : δ ∈ Gamma b) : δ ∈ Gamma a := by sorry
