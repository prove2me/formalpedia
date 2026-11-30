-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusCh.DegLam.basisMat_mul_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:17:16.557326+00:00
-- url     : https://prove2.me/submissions/143d962b-9f90-41d0-9849-a7da25b5d67b

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_2b.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicDegreeFormula
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_20.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeMulIdempotentRange
import Theorems.hex_a1.hex_3a.Thm_GlobalTheory_CompanionTheory_TorusCh_DegLam_exists_coord
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh GlobalTheory.CompanionTheory.TorusCh.DegLam
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.TorusCh.DegLam
theorem _root_.solution {e : Matrix (Fin n) (Fin n) E}
    {L : Matrix (Fin (Module.finrank E (LinearMap.range (Matrix.toLin' e)))) (Fin n) E}
    (hL : L * basisMat (LinearMap.range (Matrix.toLin' e)) = 1) :
    basisMat (LinearMap.range (Matrix.toLin' e)) * (L * e) = e := by
  refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
  obtain ⟨c, hc⟩ := exists_coord (LinearMap.range (Matrix.toLin' e)) (e *ᵥ y)
    ⟨y, by rw [Matrix.toLin'_apply]⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hc, Matrix.mulVec_mulVec c L, hL, Matrix.one_mulVec]
end GlobalTheory.CompanionTheory.TorusCh.DegLam
