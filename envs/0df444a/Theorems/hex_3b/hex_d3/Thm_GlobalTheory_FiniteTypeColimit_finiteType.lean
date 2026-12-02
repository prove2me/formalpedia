-- Prove2me | Theorems.hex_3b.hex_d3.Thm_GlobalTheory_FiniteTypeColimit_finiteType
-- name    : GlobalTheory.FiniteTypeColimit.finiteType
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:24:57.897957+00:00
-- url     : https://prove2.me/theorems/3bd354e2-4817-5f46-a576-f8c9ddc516c7
-- title:
--   Finite Type Colimit: finite Type
-- statement:
--   The Finite Type Colimit construction uses the finite Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFilteredColimitFiniteTypeIntRings.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFilteredColimitFiniteTypeIntRings.lean#L29-L34

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_d1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFilteredColimitFiniteTypeIntRings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.FiniteTypeColimit
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct

theorem GlobalTheory.FiniteTypeColimit.finiteType (A : CommRingCat.{0}) (t : Finset A) :
    Algebra.FiniteType ℤ ((_root_.GlobalTheory.FiniteTypeColimit.diagram A).obj t) := by sorry
