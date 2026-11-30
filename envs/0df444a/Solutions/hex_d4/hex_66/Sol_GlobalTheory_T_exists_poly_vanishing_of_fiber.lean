-- Prove2me | solution 1 for GlobalTheory.T.exists_poly_vanishing_of_fiber
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T18:22:39.055292+00:00
-- url     : https://prove2.me/submissions/84fe25f4-575d-444b-bfa1-715a5d55e256

import Mathlib
import Definitions.hex_a4.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyVanishingOfFibre
import Mathlib
import Definitions.hex_47.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtChart
import Definitions.hex_85.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyVanishingOfFibreStatement
import Theorems.hex_7a.hex_2b.Thm_GlobalTheory_DenseSec_exists_poly_vanishing_of_fibre


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (A : Type) [CommRing A] [Algebra R A] (g : ℕ) (t : Fin g → A) (h : A), GlobalTheory.DenseSec.EtChart R A t h → ∀ (Ω : Type) [Field Ω] [Algebra R Ω], IrreducibleSpace (PrimeSpectrum (TensorProduct R Ω A)) → ∀ f : TensorProduct R Ω A, ¬ IsNilpotent f → ∃ Q : MvPolynomial (Fin g) Ω, Q ≠ 0 ∧ ∀ a : A →ₐ[R] Ω, a h ≠ 0 → GlobalTheory.DenseSec.pt a f = 0 → MvPolynomial.eval (fun i => a (t i)) Q = 0 := by
  first | exact @GlobalTheory.DenseSec.exists_poly_vanishing_of_fibre | exact GlobalTheory.DenseSec.exists_poly_vanishing_of_fibre | (intros; apply GlobalTheory.DenseSec.exists_poly_vanishing_of_fibre <;> assumption)
end _root_.GlobalTheory.T
