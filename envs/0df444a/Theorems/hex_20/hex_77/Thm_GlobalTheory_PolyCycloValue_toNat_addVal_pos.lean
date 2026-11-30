-- Prove2me | Theorems.hex_20.hex_77.Thm_GlobalTheory_PolyCycloValue_toNat_addVal_pos
-- name    : GlobalTheory.PolyCycloValue.toNat_addVal_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:49:06.816707+00:00
-- url     : https://prove2.me/theorems/207790a8-e181-533b-a0b1-e9e9f411432d
-- title:
--   Poly Cyclo Value: to Nat add Val pos
-- statement:
--   The Poly Cyclo Value construction uses the to Nat add Val pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValuationPolynomialAtRootOfUnitySubOne.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValuationPolynomialAtRootOfUnitySubOne.lean#L90-L93

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_fd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedValuationPrimitiveRootPrimePowSubOneStatement
import Definitions.hex_5f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedValuationAlgebraMapEqStatement
import Definitions.hex_c1.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationPolynomialAtRootOfUnitySubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDiscreteValuationRing
open GlobalTheory GlobalTheory.PolyCycloValue
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem GlobalTheory.PolyCycloValue.toNat_addVal_pos {x : R} (hx : x ≠ 0) (hu : ¬ IsUnit x) : 0 < (addVal R x).toNat := by sorry
