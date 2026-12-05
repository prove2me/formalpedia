-- Prove2me | solution 1 for GlobalTheory.RegSch.StdPos.exists_frame_of_inverse
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:44:13.948433+00:00
-- url     : https://prove2.me/submissions/a4922fc5-98d2-41ef-a212-c6c89170f3e6

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_b9.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGoodCompatThree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.StdPos
open Formalism.UG (cT bc cT_mul cT_one)
open Matrix
variable {R : Type} [CommRing R] (s : R →+* R) {n r m : ℕ} (J : Matrix (Fin n) (Fin n) R)
theorem solution {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ ≃ Fin n) (A : Matrix (Fin n) κ R)
    (B : Matrix κ (Fin n) R) (ε : κ → Bool) (hA : cT s A * J * A = diagonal fun i => if ε i then 1 else -1)
    (h2 : B * A = 1) :
    ∃ (b : GL (Fin n) R) (δ : Fin n → Bool), (cT s b.1 * J * b.1 = diagonal fun i => if δ i then 1 else -1) ∧
      cT s (b⁻¹).1 * (b⁻¹).1 = cT s B * B := by
  have h3 : A * B = 1 := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (Fintype.card_congr e)).1 h2
  refine ⟨⟨A.submatrix id e.symm, B.submatrix e.symm id, ?_, ?_⟩, fun i => ε (e.symm i), ?_, ?_⟩
  · rw [submatrix_mul_equiv, h3, submatrix_id_id]
  · exact (submatrix_mul _ _ _ id _ Function.bijective_id).symm.trans (by rw [h2, submatrix_one_equiv])
  · have := congrArg (fun y => y.submatrix e.symm e.symm) hA
    simp only [submatrix_diagonal_equiv] at this
    exact this
  · change (cT s B).submatrix id e.symm * B.submatrix e.symm id = _
    rw [submatrix_mul_equiv, submatrix_id_id]
