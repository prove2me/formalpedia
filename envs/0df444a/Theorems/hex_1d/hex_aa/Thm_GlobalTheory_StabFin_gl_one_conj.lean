-- Prove2me | Theorems.hex_1d.hex_aa.Thm_GlobalTheory_StabFin_gl_one_conj
-- name    : GlobalTheory.StabFin.gl_one_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:08:50.159652+00:00
-- url     : https://prove2.me/theorems/1daa6493-9822-5c1c-bdfe-6ce305b56bbb
-- title:
--   Stab Fin: gl one conj
-- statement:
--   The Stab Fin construction uses the gl one conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianOneByOneIsScalar.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianOneByOneIsScalar.lean#L8-L13

import Mathlib
import Definitions.hex_d3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMemConj
import Definitions.hex_63.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianOneByOneIsScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.StabFin
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.StabFin

theorem GlobalTheory.StabFin.gl_one_conj {R : Type} [CommRing R] (x a : GL (Fin 1) R) : x * a * x⁻¹ = a := by sorry
