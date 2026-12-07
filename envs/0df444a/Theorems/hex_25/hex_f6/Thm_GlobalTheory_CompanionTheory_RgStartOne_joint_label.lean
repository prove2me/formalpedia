-- Prove2me | Theorems.hex_25.hex_f6.Thm_GlobalTheory_CompanionTheory_RgStartOne_joint_label
-- name    : GlobalTheory.CompanionTheory.RgStartOne.joint_label
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:15:03.077694+00:00
-- url     : https://prove2.me/theorems/25f683e8-bd8c-547f-91f4-26b5971c2b0e
-- title:
--   Rg Start One: joint label
-- statement:
--   The Rg Start One construction uses the joint label property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetInitial.lean#L608-L737
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetInitial.lean#L608-L737

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_13.hex_09.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_PolynomialNilpotentPath
import Definitions.hex_61.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharSub
import Definitions.hex_ab.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsEvalAtOfMem
import Definitions.hex_44.hex_7b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetInitial
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_15.hex_06.Thm_GlobalTheory_CompanionTheory_Dblock_CentreBlocks_sumPoly_coeff
import Theorems.hex_03.hex_27.Thm_GlobalTheory_CompanionTheory_Dblock_CentreBlocks_sumPoly_eval
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_CompanionTheory_Dblock_CentreBlocks_sumPoly_monic
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgStartOne
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL GlobalTheory.CompanionTheory.RgTransport
open Polynomial
open GlobalTheory.CompanionTheory.Dblock.CentreBlocks (sumPoly sumPoly_monic sumPoly_coeff sumPoly_eval)
variable {Z : Type} [AddCommGroup Z] [Module ℂ Z]

theorem GlobalTheory.CompanionTheory.RgStartOne.joint_label {n : ℕ} [Nontrivial Z] (χ : Fin n → ℂ) (d : Fin 3 → ℕ)
    (sh : Fin 3 → ℂ) (a : Fin 3 → ℕ → Module.End ℂ Z) (ha1 : ∀ i, a i (d i) = 1)
    (hcomm : ∀ i j k l, Commute (a i k) (a j l))
    (hnil : ∀ Y : ℂ, ∃ m : ℕ, ((∑ k ∈ Finset.range (d 0 + 1), (Y + sh 0) ^ k • a 0 k) *
      (∑ k ∈ Finset.range (d 1 + 1), (Y + sh 1) ^ k • a 1 k) *
      (∑ k ∈ Finset.range (d 2 + 1), (Y + sh 2) ^ k • a 2 k) -
      (∏ s, (Y + χ s)) • (1 : Module.End ℂ Z)) ^ m = 0) :
    ∃ (v : Z) (L : Fin n → Fin 3), v ≠ 0 ∧ (∀ i, (Finset.univ.filter fun s => L s = i).card = d i) ∧
      (∀ i (Y : ℂ), (∑ k ∈ Finset.range (d i + 1), (Y + sh i) ^ k • a i k) v =
        (∏ s ∈ Finset.univ.filter (fun s => L s = i), (Y + χ s)) • v) ∧
      ∀ i, 1 ≤ d i → a i (d i - 1) v =
        (∑ s ∈ Finset.univ.filter (fun s => L s = i), χ s - (d i : ℂ) * sh i) • v := by sorry
