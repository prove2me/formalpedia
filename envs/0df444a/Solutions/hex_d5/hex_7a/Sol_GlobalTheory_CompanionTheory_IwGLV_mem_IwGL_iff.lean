-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwGLV.mem_IwGL_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:02:24.179512+00:00
-- url     : https://prove2.me/submissions/9963c632-cdef-476e-bc92-b62ed913ecb6

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_d5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdInvOfBlockTriangular
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Theorems.hex_a9.hex_26.Thm_GlobalTheory_CompanionTheory_IwGLV_mem_IwGL_iff_isIw
import Theorems.hex_3b.hex_af.Thm_GlobalTheory_CompanionTheory_IwGLV_exists_lift
import Theorems.hex_29.hex_26.Thm_GlobalTheory_CompanionTheory_IwGLV_shape_of_isIw
import Theorems.hex_52.hex_6c.Thm_GlobalTheory_CompanionTheory_IwGLV_iO_mem
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift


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
theorem _root_.solution {g : GL (Fin n) L} : g ∈ IwGL L n ↔
    IsInt (g : Matrix (Fin n) (Fin n) L) ∧
      IsInt ((g⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) ∧
      ∀ i j : Fin n, j < i → Valued.v ((g : Matrix (Fin n) (Fin n) L) i j) < 1 := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := mem_IwGL_iff_isIw.1 h
    exact ⟨h1.1, h2.1, h1.2⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨g', rfl⟩ := exists_lift h1 h2
    exact iO_mem hϖ (shape_of_isIw hϖ ⟨h1, h3⟩)
end GlobalTheory.CompanionTheory.IwGLV
