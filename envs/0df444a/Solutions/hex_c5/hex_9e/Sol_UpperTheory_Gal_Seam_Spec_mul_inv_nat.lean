-- Prove2me | solution 1 for UpperTheory.Gal.Seam.Spec.mul_inv_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:36:54.936487+00:00
-- url     : https://prove2.me/submissions/c4bee775-42ff-4565-be55-f2d120408617

import Definitions.hex_52.hex_c5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_HodgeTateSpectral_HTSpecGood
import Definitions.hex_f6.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_SigCEq
import Definitions.hex_f3.hex_a9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_SpecOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Seam UpperTheory.Gal.Seam.Spec
open CrystallineSemistableComparison CrystallineSemistableComparison.HTSpecB
open GlobalTheory.HTLink
variable {R : Type} [Field R] {m : Type} [Fintype m] [DecidableEq m] {d : ℕ}
namespace UpperTheory.Gal.Seam.Spec
theorem _root_.solution {n m' n' : Type} [Fintype n] [DecidableEq n] [Fintype m'] [DecidableEq m'] [Fintype n']
    [DecidableEq n'] (H : Matrix m n R) (Φ : Matrix n m R) (H' : Matrix m' n' R) (Φ' : Matrix n' m' R) (E : Matrix n' n R)
    (G : Matrix m' m R) (h1 : Φ' * H' = 1) (h2 : H * Φ = 1) (h : H' * E = G * H) : E * Φ = Φ' * G := by
  calc E * Φ = Φ' * H' * E * Φ := by rw [h1, Matrix.one_mul]
    _ = Φ' * (G * H) * Φ := by rw [Matrix.mul_assoc Φ' H' E, h]
    _ = Φ' * G := by rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
end UpperTheory.Gal.Seam.Spec
