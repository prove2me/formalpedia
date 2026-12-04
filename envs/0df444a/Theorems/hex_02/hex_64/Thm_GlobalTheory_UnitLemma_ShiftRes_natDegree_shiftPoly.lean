-- Prove2me | Theorems.hex_02.hex_64.Thm_GlobalTheory_UnitLemma_ShiftRes_natDegree_shiftPoly
-- name    : GlobalTheory.UnitLemma.ShiftRes.natDegree_shiftPoly
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:28:33.358832+00:00
-- url     : https://prove2.me/theorems/0264728b-41af-5f72-9322-39ddcb1bce29
-- title:
--   Shift Res: nat Degree shift Poly
-- statement:
--   The Shift Res construction uses the nat Degree shift Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValResultantCharpolyShiftedUnitAdjoinRoot.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValResultantCharpolyShiftedUnitAdjoinRoot.lean#L17-L20

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_53.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValResultantCharpolyShiftedUnitAdjoinRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.ShiftRes

theorem GlobalTheory.UnitLemma.ShiftRes.natDegree_shiftPoly {F : Type} [Field F] (t s : F) (ht : t ≠ 0) (p : F[X]) :
    (shiftPoly t s p).natDegree = p.natDegree := by sorry
