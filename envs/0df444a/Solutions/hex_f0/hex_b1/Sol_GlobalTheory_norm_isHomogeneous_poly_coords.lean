-- Prove2me | solution 1 for GlobalTheory.norm_isHomogeneous_poly_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:32:11.246484+00:00
-- url     : https://prove2.me/submissions/a07b81ac-de1c-47a8-8b25-2cb37c2c744f

import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_a7.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Imports
import Definitions.hex_f8.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraNormEqHomogeneousPolynomialInCoordinates
import Theorems.hex_ef.hex_3b.Thm_GlobalTheory_IdealPowerMembership_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L],
      ∃ f : MvPolynomial (Fin (Module.finrank K L)) K, f.IsHomogeneous (Module.finrank K L) ∧
        ∀ x : L, Algebra.norm K x =
          MvPolynomial.eval (fun i => (Module.finBasis K L).repr x i) f := by
  first
  | exact @_root_.GlobalTheory.IdealPowerMembership.main
  | exact _root_.GlobalTheory.IdealPowerMembership.main
  | (apply _root_.GlobalTheory.IdealPowerMembership.main <;> assumption)
  | (intros; apply _root_.GlobalTheory.IdealPowerMembership.main <;> assumption)
  | (intros; apply @_root_.GlobalTheory.IdealPowerMembership.main <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.IdealPowerMembership.main ..)
end GlobalTheory
