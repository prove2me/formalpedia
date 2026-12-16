-- Prove2me | solution 1 for GlobalTheory.AdForm.LevChiTop.exists_deep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:32:02.368268+00:00
-- url     : https://prove2.me/submissions/e90b96bb-0272-4bc1-82f9-66bcb0cd73bc

import Mathlib
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PinColL
import Definitions.hex_ed.hex_27.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopLevExists
import Definitions.hex_98.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StpTopIdxEq
import Definitions.hex_4b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtMMulVecFix
import Definitions.hex_32.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelElt
import Definitions.hex_39.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsPtOfOfRat
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_32.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChiPowOfLevG
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_09.hex_2d.Thm_GlobalTheory_Mem_Col2_AdPlace_bc_prV_eq_one_of_adAt
import Theorems.hex_fe.hex_1e.Thm_GlobalTheory_Mem_Col2_AdT_AdelicValuationDictionary_entry_iff
import Theorems.hex_ac.hex_0f.Thm_GlobalTheory_Mem_Col2_AdT_Opn_exists_depth_step
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.LevChiTop
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
open GlobalTheory.Mem.Col2.TilX
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
namespace GlobalTheory.AdForm.LevChiTop
theorem _root_.solution (hc : CMData F E) {n T f : ℕ} {J : Matrix (Fin n) (Fin n) E} (hJ : J = 1)
    {bad : Set (HeightOneSpectrum (𝓞 F))} (S : StepLevel F E hc.sig J T f bad) (P : HeightOneSpectrum (𝓞 E))
    (hq : Valued.v ((qOf P : ℕ) : P.adicCompletion E) = WithZero.exp (-1 : ℤ))
    (hu : (conjPrime₂ P).under (𝓞 F) = P.under (𝓞 F)) :
    ∃ N : ℕ, ∀ w ∈ UAd hc n, Deep P N w → w ∈ S.U := by
  obtain ⟨N, hN⟩ := Opn.exists_depth_step hc hJ S P (P.under (𝓞 F)) rfl
  subst hJ
  refine ⟨N, fun w hw hd => hN w hw (fun v' hv' => ?_) fun r s => (AdelicValuationDictionary.entry_iff P hq N w r s).2 (hd.2 r s)⟩
  refine AdPlace.bc_prV_eq_one_of_adAt _ _ _ v' w fun P' hP' => hd.1 P' (fun e => hv' ?_) fun e => hv' ?_
  · rw [← hP', e]
  · rw [← hP', e, hu]
end GlobalTheory.AdForm.LevChiTop
