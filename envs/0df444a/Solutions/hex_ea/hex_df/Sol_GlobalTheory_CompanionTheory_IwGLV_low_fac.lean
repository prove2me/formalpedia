-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwGLV.low_fac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:02:56.263538+00:00
-- url     : https://prove2.me/submissions/b58b62cf-ffac-4cae-a450-63c4432cafa2

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_d5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdInvOfBlockTriangular
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Theorems.hex_0a.hex_bd.Thm_GlobalTheory_CompanionTheory_IwGLV_mem_lowSub
import Theorems.hex_33.hex_74.Thm_GlobalTheory_CompanionTheory_IwGLV_iO_apply
import Theorems.hex_52.hex_6c.Thm_GlobalTheory_CompanionTheory_IwGLV_iO_mem
import Theorems.hex_09.hex_59.Thm_GlobalTheory_IwahoriFactor_LowerUnip_shape
import Theorems.hex_34.hex_11.Thm_GlobalTheory_IwahoriFactor_UpperUnip_shape


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.IwahoriFactor
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwGLV
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
variable {ϖ : L}
  (hϖ : Valued.v ϖ = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)))
include hϖ
namespace GlobalTheory.CompanionTheory.IwGLV
theorem _root_.solution {l : Matrix (Fin n) (Fin n) (OL L)} (hl : LowerUnip (piO hϖ) l) :
    ∃ U : GL (Fin n) (OL L), (U : Matrix (Fin n) (Fin n) (OL L)) = l ∧
      iO L n U ∈ IwGL L n ⊓ lowSub := by
  obtain ⟨U, rfl⟩ : ∃ U : GL (Fin n) (OL L), (U : Matrix (Fin n) (Fin n) (OL L)) = l :=
    ⟨Matrix.nonsingInvUnit l (by rw [hl.det]; exact isUnit_one), rfl⟩
  refine ⟨U, rfl, iO_mem hϖ (hl.shape _), mem_lowSub.2 ⟨fun i j hji => ?_, fun i => ?_⟩⟩
  · rw [iO_apply, (hl i j).1 hji]; rfl
  · rw [iO_apply, (hl i i).2.1 rfl]; rfl
end GlobalTheory.CompanionTheory.IwGLV
