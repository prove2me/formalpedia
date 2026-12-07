-- Prove2me | solution 1 for P2M_PositivityTheory_RgBcC_Bridge_rd_along__4ea1a177810e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:45:18.197254+00:00
-- url     : https://prove2.me/submissions/90ca014f-56e0-40dc-83c7-d4c4e4446e55

import Definitions.hex_19.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_NatDegreeDefectGelf
import Definitions.hex_d3.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirSignatureMemCenter
import Definitions.hex_79.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MapSingleAtEmb
import Mathlib
import Definitions.hex_a6.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterThetaInvariantExponent
import Definitions.hex_11.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_PChart
import Theorems.hex_81.hex_8c.Thm_PositivityTheory_RgBcC_Bridge_rd_along
import Theorems.hex_1f.hex_d8.Thm_GlobalTheory_CuspRep_lieS_apply
import Theorems.hex_a9.hex_fc.Thm_GlobalTheory_OneRep_map_single_atEmb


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
theorem _root_.solution (w : InfinitePlace E) (g : GA E a) (φ : Sm E a) (i j : Fin a) (z : ℂ)
    {x : Matrix (Fin a) (Fin a) ℂ} (hx : x ∈ PositivityTheory.RgBcC.GLs a) :
    PositivityTheory.RgBcC.Rd (Matrix.single i j z) (along w g φ.1) x = along w g (lieS E a i j (atEmb w.embedding z) φ).1 x := by
  rw [rd_along w g φ _ hx, GlobalTheory.OneRep.map_single_atEmb, lieS_apply]
  rfl
end PositivityTheory.RgBcC.Bridge
