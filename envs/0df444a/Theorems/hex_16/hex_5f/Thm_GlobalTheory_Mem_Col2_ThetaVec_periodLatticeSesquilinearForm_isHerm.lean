-- Prove2me | Theorems.hex_16.hex_5f.Thm_GlobalTheory_Mem_Col2_ThetaVec_periodLatticeSesquilinearForm_isHerm
-- name    : GlobalTheory.Mem.Col2.ThetaVec.periodLatticeSesquilinearForm_isHerm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T23:32:30.530114+00:00
-- url     : https://prove2.me/theorems/165fd470-e311-46f1-b739-acedb85234be
-- title:
--   Theta Vec: period Lattice Sesquilinear Form is Herm
-- statement:
--   The Theta Vec construction uses the period Lattice Sesquilinear Form is Herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodLatticeSesquilinearFormIsHerm.lean#L59-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodLatticeSesquilinearFormIsHerm.lean#L59-L59

import Mathlib
import Definitions.hex_d1.hex_7b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_ProductThetaMem
import Definitions.hex_e6.hex_06.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_HasSumLocallyUniformlyWeierstrassZetaExcept
import Definitions.hex_7a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralDensEqZero
import Definitions.hex_0b.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodLatticeSesquilinearFormIsHerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ThetaVec
open Formalism.L2.Th1 Formalism.L2.Th1.H Complex GlobalTheory.ThetaInter
open scoped BigOperators ComplexConjugate Real
variable (L : PeriodPair)

theorem GlobalTheory.Mem.Col2.ThetaVec.periodLatticeSesquilinearForm_isHerm : IsHerm (form1 L) := by sorry
