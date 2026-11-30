-- Prove2me | Theorems.hex_42.hex_a8.Thm_GlobalTheory_HostQuadUnits_four_lt_d
-- name    : GlobalTheory.HostQuadUnits.four_lt_d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:03:31.063549+00:00
-- url     : https://prove2.me/theorems/42a884b5-268e-5f06-b918-d5d0d06a187a
-- title:
--   Host Quad Units: four lt d
-- statement:
--   The Host Quad Units construction uses the four lt d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HostImagQuadraticIsGaloisUnitsPmOne.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HostImagQuadraticIsGaloisUnitsPmOne.lean#L9-L11

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b7.hex_d2.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_AnnihilatorMulRelativeDifferent
import Definitions.hex_c3.hex_60.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsBasisEmbedding
import Definitions.hex_6e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HostImagQuadraticIsGaloisUnitsPmOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.HostQuadUnits

theorem GlobalTheory.HostQuadUnits.four_lt_d (D : Formalism.BasicNotions.D7) : 4 < D.host.d := by sorry
