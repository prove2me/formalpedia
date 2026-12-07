-- Prove2me | solution 1 for PositivityTheory.RgBcC.Bridge.isUnit_atW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:58:56.736856+00:00
-- url     : https://prove2.me/submissions/44e7231c-cafd-4ad2-a2d4-a749cdd47ffb

import Definitions.hex_19.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_NatDegreeDefectGelf
import Definitions.hex_d3.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirSignatureMemCenter
import Definitions.hex_79.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MapSingleAtEmb
import Mathlib
import Definitions.hex_a6.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterThetaInvariantExponent
import Definitions.hex_11.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_PChart
import Theorems.hex_7c.hex_27.Thm_PositivityTheory_RgBcC_Bridge_atW_one
import Theorems.hex_b6.hex_33.Thm_PositivityTheory_RgBcC_Bridge_atW_mul
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep Polynomial Finset
open scoped ContDiff
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Bridge
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace PositivityTheory.RgBcC.Bridge
theorem _root_.solution (w : InfinitePlace E) {x : Matrix (Fin a) (Fin a) ℂ} (hx : x ∈ PositivityTheory.RgBcC.GLs a) :
    atW w x ∈ invSet E a := by
  have hx' : IsUnit x.det := isUnit_iff_ne_zero.mpr hx
  have h1 : Matrix.of (atW w x) * Matrix.of (atW w x⁻¹) = 1 := by
    rw [atW_mul, Matrix.mul_nonsing_inv _ hx', atW_one]; rfl
  have h2 : Matrix.of (atW w x⁻¹) * Matrix.of (atW w x) = 1 := by
    rw [atW_mul, Matrix.nonsing_inv_mul _ hx', atW_one]; rfl
  exact ⟨⟨_, _, h1, h2⟩, rfl⟩
end PositivityTheory.RgBcC.Bridge
