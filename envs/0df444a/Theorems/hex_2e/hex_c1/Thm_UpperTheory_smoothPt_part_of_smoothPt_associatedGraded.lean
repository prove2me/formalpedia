-- Prove2me | Theorems.hex_2e.hex_c1.Thm_UpperTheory_smoothPt_part_of_smoothPt_associatedGraded
-- name    : UpperTheory.smoothPt_part_of_smoothPt_associatedGraded
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:41:48.688644+00:00
-- url     : https://prove2.me/theorems/2ec1ffaa-527e-5d27-abde-38c7bec05eb1
-- title:
--   Upper Theory: smooth Pt part of smooth Pt associated Graded
-- statement:
--   The Upper Theory construction uses the smooth Pt part of smooth Pt associated Graded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/SmoothPtPartOfSmoothPtAssociatedGraded.lean#L79-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/SmoothPtPartOfSmoothPtAssociatedGraded.lean#L79-L115

import Definitions.hex_40.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExDefs
import Definitions.hex_02.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_KerPow
import Definitions.hex_06.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SmoothPtPartOfSmoothPtAssociatedGraded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement

theorem UpperTheory.smoothPt_part_of_smoothPt_associatedGraded :
    ∀ (O X R : Type) [CommRing O] [IsDomain O] [AddCommGroup X] [DecidableEq X] [Module.Free ℤ X] [Module.Finite ℤ X] [CommRing R] [Algebra O R] (W : WPres O X R) (h : W.HasOrigin) (n : X → ℕ), SmoothPt W.gr (W.originA h) n → SmoothPt W.part (W.origin h) n := by sorry
