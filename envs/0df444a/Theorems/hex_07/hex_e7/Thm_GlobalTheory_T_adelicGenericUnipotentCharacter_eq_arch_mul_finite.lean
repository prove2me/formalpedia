-- Prove2me | Theorems.hex_07.hex_e7.Thm_GlobalTheory_T_adelicGenericUnipotentCharacter_eq_arch_mul_finite
-- name    : GlobalTheory.T.adelicGenericUnipotentCharacter_eq_arch_mul_finite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:59:44.783439+00:00
-- url     : https://prove2.me/theorems/07e7650a-8e08-55b4-97cd-10f6ee1d8bf0
-- title:
--   T: adelic Generic Unipotent Character eq arch mul finite
-- statement:
--   The T construction uses the adelic Generic Unipotent Character eq arch mul finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicGenericUnipotentCharacterEqArchMulFiniteStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicGenericUnipotentCharacterEqArchMulFiniteStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicGenericUnipotentCharacterEqArchMulFinite
import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperDiagEqSdM
import Definitions.hex_2a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicGenericUnipotentCharacterEqArchMulFiniteStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix MeasureTheory GlobalTheory.WhitBump
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adelicGenericUnipotentCharacter_eq_arch_mul_finite : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ) (u : GA E n), GlobalTheory.JSW.psiN u = psiInf (sdM ((GeneralLinearGroup.map (pInf E) u : GL (Fin n) (Cinf E)) : Matrix (Fin n) (Fin n) (Cinf E))) * psiFin (GlobalTheory.Whittaker.superDiag (GeneralLinearGroup.map (pFin E) u)) := by sorry
