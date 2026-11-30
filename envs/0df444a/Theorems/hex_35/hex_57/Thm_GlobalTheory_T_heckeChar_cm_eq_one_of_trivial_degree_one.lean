-- Prove2me | Theorems.hex_35.hex_57.Thm_GlobalTheory_T_heckeChar_cm_eq_one_of_trivial_degree_one
-- name    : GlobalTheory.T.heckeChar_cm_eq_one_of_trivial_degree_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:37:32.993383+00:00
-- url     : https://prove2.me/theorems/35578b16-0017-5886-938f-6dc5908bec33
-- title:
--   T: hecke Char cm eq one of trivial degree one
-- statement:
--   The T construction uses the hecke Char cm eq one of trivial degree one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharCmEqOneOfTrivialDegreeOneStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharCmEqOneOfTrivialDegreeOneStatement.lean#L6-L7

import Mathlib
import Definitions.hex_dc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharCmEqOneOfTrivialDegreeOne
import Definitions.hex_c5.hex_78.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DegOneIffSurjective
import Definitions.hex_19.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharCmEqOneOfTrivialDegreeOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain HeckeValGen GlobalTheory.HeckeSplit
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.heckeChar_cm_eq_one_of_trivial_degree_one : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyReal F] [IsTotallyComplex E] [Algebra.IsQuadraticExtension F E] (χ : Ideles E →* ℂˣ), IsHeckeChar E χ → (∀ᶠ w in Filter.cofinite, DegOne F w → TrivAt χ w) → χ = 1 := by sorry
