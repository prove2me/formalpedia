-- Prove2me | Theorems.hex_08.hex_5f.Thm_UpperTheory_supportDoubleComplex_isAdmissible
-- name    : UpperTheory.supportDoubleComplex_isAdmissible
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:46:38.839764+00:00
-- url     : https://prove2.me/theorems/085f8b75-7280-5e9b-9415-c0312a5aa0fa
-- title:
--   Upper Theory: support Double Complex is Admissible
-- statement:
--   The Upper Theory construction uses the support Double Complex is Admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/SupportDoubleComplexIsAdmissible.lean#L60-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/SupportDoubleComplexIsAdmissible.lean#L60-L91

import Mathlib
import Definitions.hex_5b.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_FaceRes
import Definitions.hex_56.hex_f4.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SupportDoubleComplexIsAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut UpperTheory.Et.Prd

theorem UpperTheory.supportDoubleComplex_isAdmissible :
    ∀ (R : Type) [CommRing R] (E : Spc) (Z : Sub E) (K : Cx R) (m : ℤ), (famDC Z K m).Ok := by sorry
