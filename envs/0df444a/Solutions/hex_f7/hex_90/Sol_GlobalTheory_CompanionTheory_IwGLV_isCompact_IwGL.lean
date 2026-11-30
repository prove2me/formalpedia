-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwGLV.isCompact_IwGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:27:48.518136+00:00
-- url     : https://prove2.me/submissions/142b084d-459e-4795-ae10-24b226a2f56e

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_d5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdInvOfBlockTriangular
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Theorems.hex_a9.hex_26.Thm_GlobalTheory_CompanionTheory_IwGLV_mem_IwGL_iff_isIw
import Theorems.hex_13.hex_6d.Thm_GlobalTheory_CompanionTheory_IwGLV_isOpen_IwGL
import Theorems.hex_d6.hex_d2.Thm_GlobalTheory_CompanionTheory_IwGLV_isCompact_isInt
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod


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
namespace GlobalTheory.CompanionTheory.IwGLV
theorem _root_.solution [CompleteSpace L] {ϖ : L} {σ : L →+* L} {q : ℕ} (h : IsUnramInv ϖ σ q) :
    IsCompact ((IwGL L n : Subgroup (GL (Fin n) L)) : Set (GL (Fin n) L)) := by
  have hK := isCompact_isInt (n := n) h
  have hK' : IsCompact (MulOpposite.unop ⁻¹' {m : Matrix (Fin n) (Fin n) L | IsInt m}) :=
    (MulOpposite.opHomeomorph (M := Matrix (Fin n) (Fin n) L)).symm.isCompact_preimage.2 hK
  have hc := Units.isClosedEmbedding_embedProduct
    (α := Matrix (Fin n) (Fin n) L) |>.isCompact_preimage (hK.prod hK')
  refine hc.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ isOpen_IwGL) ?_
  intro g hg
  obtain ⟨h1, h2⟩ := mem_IwGL_iff_isIw.1 hg
  exact ⟨h1.1, h2.1⟩
end GlobalTheory.CompanionTheory.IwGLV
