-- Prove2me | Theorems.hex_1e.hex_d5.Thm_GlobalTheory_TrEll_hform_eq_vecMul
-- name    : GlobalTheory.TrEll.hform_eq_vecMul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:43:08.990931+00:00
-- url     : https://prove2.me/theorems/1ed53472-4ec6-59f7-8189-41082833e408
-- title:
--   Tr Ell: hform eq vec Mul
-- statement:
--   The Tr Ell construction uses the hform eq vec Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormClassesIffConjUnitaryTorusEllipticElements.lean#L98-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormClassesIffConjUnitaryTorusEllipticElements.lean#L98-L101

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_b6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormClassesIffConjUnitaryTorusEllipticElements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEll
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r n : ℕ} {P : PPol σ r}
  {k : Type} [CommRing k] [Algebra F k]

theorem GlobalTheory.TrEll.hform_eq_vecMul {A : Type} [CommRing A] (s : A →+* A) (G : Matrix (Fin n) (Fin n) A) (a b : Fin n → A) :
    Formalism.UG.hform s G a b = Matrix.vecMul (fun i => s (a i)) G ⬝ᵥ b := by sorry
