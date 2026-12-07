-- Prove2me | solution 1 for GlobalTheory.MixPer.Check.mixT_nB_nC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:34:37.569408+00:00
-- url     : https://prove2.me/submissions/c54fb6a5-bd01-4732-8000-74b0e1622682

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_7d.hex_87.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SymplecticAdjointInclusionZero
import Theorems.hex_67.hex_81.Thm_GlobalTheory_MixPer_Check_mixT_comp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_c2.hex_52.Thm_GlobalTheory_MixModel_HypDec_nB_inv
import Theorems.hex_05.hex_8f.Thm_GlobalTheory_MixModel_HypDec_nB_j0
import Theorems.hex_27.hex_d0.Thm_GlobalTheory_MixModel_HypDec_nB_jX
import Theorems.hex_6d.hex_49.Thm_GlobalTheory_MixModel_HypDec_nC_inv
import Theorems.hex_40.hex_91.Thm_GlobalTheory_MixModel_HypDec_nC_j0
import Theorems.hex_b8.hex_f1.Thm_GlobalTheory_MixModel_HypDec_nC_jX
import Theorems.hex_c7.hex_f6.Thm_GlobalTheory_MixModel_HypDec_pY_nB
import Theorems.hex_76.hex_f9.Thm_GlobalTheory_MixModel_HypDec_pY_nC
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.Check
variable {D : D7}
namespace GlobalTheory.MixPer.Check
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {S T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ)
    {μ : Measure (Mx D ρ S.rank)} {𝓕 : Set (Mx D ρ S.rank)} (hμ : IsCovolOne (ratMx D ρ S.rank) μ 𝓕)
    {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) (b : Mx D ρ T₀.rank) (c : skewA D ρ) (y : Mx D S.rank ρ) :
    d.mixT S ψ μ 𝓕 (fun w => f (mt T (d.nB b * d.nC c)⁻¹ ⬝ w)) y =
      jacT ψ d S y (d.nB b * d.nC c) (d.mixT S ψ μ 𝓕 f y) := by
  refine mixT_comp d _ (-b) y hμ hf ?_ ?_ ?_ <;> rw [_root_.mul_inv_rev, d.nB_inv, d.nC_inv, mt_mul]
  · rw [Matrix.mul_assoc, d.nB_jX, d.nC_jX]
  · rw [Matrix.mul_assoc, d.nB_j0, Matrix.mul_add, d.nC_j0, cancel₂ (d.nC_jX _)]
  · rw [← Matrix.mul_assoc, d.pY_nC, d.pY_nB]
end GlobalTheory.MixPer.Check
