-- Prove2me | solution 1 for GlobalTheory.Harm.map_rowAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:34:46.60918+00:00
-- url     : https://prove2.me/submissions/7c972faa-8f73-4bcb-93d3-04febdbd2c93

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
variable [Fintype κ]
namespace GlobalTheory.Harm
theorem _root_.solution (f : R →+* S) (t : T) (r r' : Fin p ⊕ Fin q) (s : R) (P : Poly R T p q κ) :
    MvPolynomial.map f (rowAdd t r r' s P) = rowAdd t r r' (f s) (MvPolynomial.map f P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [algHom_C]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P v hP =>
    obtain ⟨t', r'', k⟩ := v
    rw [map_mul, map_mul, map_mul, map_mul, hP, map_X, rowAdd_X, rowAdd_X]
    split_ifs <;> simp
end GlobalTheory.Harm
