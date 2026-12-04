-- Prove2me | Theorems.hex_15.hex_b1.Thm_GlobalTheory_T_hermitianData_with_term_single_orbit_primeTo
-- name    : GlobalTheory.T.hermitianData_with_term_single_orbit_primeTo
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:37:29.279765+00:00
-- url     : https://prove2.me/theorems/15b1c243-e133-5ce7-8170-1eefe23cecaa
-- title:
--   T: hermitian Data with term single orbit prime To
-- statement:
--   The T construction uses the hermitian Data with term single orbit prime To property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianDataWithTermSingleOrbitPrimeToStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianDataWithTermSingleOrbitPrimeToStatement.lean#L7-L8

import Mathlib
import Definitions.hex_41.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDataWithTermSingleOrbitPrimeTo
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_8d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDataWithTermSingleOrbitPrimeToStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hermitianData_with_term_single_orbit_primeTo : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r : ℕ), ∀ (k : ℕ) (P : FPair H r), Module.finrank E V = k + 2 * r + 1 → P.RelG (theta M) → P.PrimeTo → ∀ (d d' : Datum P) (t t' : Term V M r), IsTermOver P d t → IsTermOver P d' t' → Datum.Rel d d' := by sorry
