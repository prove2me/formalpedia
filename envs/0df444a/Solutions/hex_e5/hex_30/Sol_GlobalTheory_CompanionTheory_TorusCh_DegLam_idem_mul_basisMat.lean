-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusCh.DegLam.idem_mul_basisMat
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:21:36.493413+00:00
-- url     : https://prove2.me/submissions/623ecb7e-aeaf-4e56-819c-b35a7fe41180

import Definitions.hex_2b.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicDegreeFormula
import Definitions.hex_20.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeMulIdempotentRange
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Mathlib
import Mathlib.Tactic
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
set_option maxHeartbeats 1000000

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
theorem _root_.solution {e : Matrix (Fin n) (Fin n) E} (he : e * e = e) :
    e * basisMat (LinearMap.range (Matrix.toLin' e)) = basisMat (LinearMap.range (Matrix.toLin' e))  := by
  ext i j
  set b := (Module.finBasis E (LinearMap.range (Matrix.toLin' e)) j : Fin n → E) with hbdef
  have hb : b ∈ LinearMap.range (Matrix.toLin' e) := Submodule.coe_mem _
  obtain ⟨v, hv⟩ := hb
  have h1 : e *ᵥ b = b := by
    rw [← hv]
    simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, he]
  have h2 := congrFun h1 i
  simpa [basisMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, hbdef] using h2

