-- Prove2me | Theorems.hex_2d.hex_35.Thm_GlobalTheory_TorRef_sysEx_of_polEx
-- name    : GlobalTheory.TorRef.sysEx_of_polEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:32:09.720482+00:00
-- url     : https://prove2.me/theorems/2d359947-9821-5da2-ab28-b68e429eef68
-- title:
--   Tor Ref: sys Ex of pol Ex
-- statement:
--   The Tor Ref construction uses the sys Ex of pol Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SysExOfPolEx.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SysExOfPolEx.lean#L16-L18

import Mathlib
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
import Definitions.hex_a6.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialMapHoldsStatement
import Definitions.hex_e8.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialStableOfMapStatement
import Definitions.hex_34.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialTransitionOfMapStatement
import Definitions.hex_8c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialSupportHoldsStatement
import Definitions.hex_63.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialArcHoldsStatement
import Definitions.hex_b4.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalHoldsStatement
import Definitions.hex_bc.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialDescentOfMapStatement
import Definitions.hex_16.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPolEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ShFam GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef

theorem GlobalTheory.TorRef.sysEx_of_polEx : PolExSt → SysExSt := by sorry
