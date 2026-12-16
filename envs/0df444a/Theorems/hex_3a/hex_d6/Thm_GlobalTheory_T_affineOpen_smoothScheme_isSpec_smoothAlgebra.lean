-- Prove2me | Theorems.hex_3a.hex_d6.Thm_GlobalTheory_T_affineOpen_smoothScheme_isSpec_smoothAlgebra
-- name    : GlobalTheory.T.affineOpen_smoothScheme_isSpec_smoothAlgebra
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:23:07.838273+00:00
-- url     : https://prove2.me/theorems/3ad601d0-8496-5af1-9277-c4fac2e26376
-- title:
--   T: affine Open smooth Scheme is Spec smooth Algebra
-- statement:
--   The T construction uses the affine Open smooth Scheme is Spec smooth Algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineOpenSmoothSchemeIsSpecSmoothAlgebraStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineOpenSmoothSchemeIsSpecSmoothAlgebraStatement.lean#L10-L11

import Mathlib
import Definitions.hex_e0.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenSmoothSchemeIsSpecSmoothAlgebra
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_05.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenSmoothSchemeIsSpecSmoothAlgebraStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.affineOpen_smoothScheme_isSpec_smoothAlgebra : ∀ (R : Type) [CommRing R] (Y : Over (Sp R)), Smooth Y.hom → ∀ (W : Y.left.Opens), IsAffineOpen W → ∃ (O : Type) (_ : CommRing O) (_ : Algebra R O) (k : Sp O ⟶ Y.left) (_ : IsOpenImmersion k), k.opensRange = W ∧ k ≫ Y.hom = spMap (algebraMap R O) ∧ Algebra.Smooth R O := by sorry
