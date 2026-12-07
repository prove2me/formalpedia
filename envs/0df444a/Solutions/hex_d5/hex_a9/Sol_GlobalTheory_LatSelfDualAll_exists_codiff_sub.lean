-- Prove2me | solution 1 for GlobalTheory.LatSelfDualAll.exists_codiff_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:18:13.758894+00:00
-- url     : https://prove2.me/submissions/51185c8c-2964-45a4-b084-4b2cbc783406

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_07.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeInertPlaceSelfDual
import Definitions.hex_fb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPrimeAdditiveCharacterUnramified
import Definitions.hex_8d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_6f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergLatticeSelfDualEveryFinitePlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_fd.hex_4f.Thm_GlobalTheory_Idele_mem_adelicIdeal_one_iff
import Theorems.hex_4a.hex_4f.Thm_GlobalTheory_LatVacArith_psi_fin_rat
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_bd.hex_54.Thm_GlobalTheory_SplitUnram_mem_adelicIdeal_codiff_iff
import Theorems.hex_cf.hex_82.Thm_GlobalTheory_StdDual_codiff_ne_zero
import Theorems.hex_a3.hex_e1.Thm_GlobalTheory_StdDual_mem_adelicIdeal_codiff_iff
import Theorems.hex_a7.hex_05.Thm_GlobalTheory_StdDual_one_le_codiff
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.Idele WithZero
open scoped TensorProduct Matrix nonZeroDivisors
open GlobalTheory.StdDual (codiff codiff_ne_zero one_le_codiff)
noncomputable section
open GlobalTheory GlobalTheory.LatSelfDualAll
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.LatSelfDualAll
theorem _root_.solution {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (v : Pl F) (c : Fv F v)
    (h : ∀ y ∈ v.adicCompletionIntegers F, psiLoc ψ v (c * y) = 1) :
    ∃ f : F, f ∈ codiff F ∧ c - algebraMap F (Fv F v) f ∈ v.adicCompletionIntegers F := by
  set α : Af F := singleFin v c with hα
  have hmem : α ∈ adelicIdeal (codiff F) := by
    rw [GlobalTheory.SplitUnram.mem_adelicIdeal_codiff_iff hψ.1 (GlobalTheory.LatVacArith.psi_fin_rat hψ)]
    intro β hβ
    have e : β * α = singleFin v (c * β v) := by
      apply af_ext
      intro u
      by_cases hu : u = v
      · subst hu
        rw [map_mul, hα, evalV_singleFin_self, evalV_singleFin_self]
        change β u * c = c * β u
        ring
      · rw [map_mul, hα, evalV_singleFin_ne hu, evalV_singleFin_ne hu, mul_zero]
    rw [e]
    exact h _ (hβ v)
  obtain ⟨x, hx⟩ := exists_sub_mem_adelicIdeal (one_ne_zero (α := FractionalIdeal (𝓞 F)⁰ F)) α
  have hx1 := mem_adelicIdeal_one_iff.1 hx
  have hle : α - algebraMap F (Af F) x ∈ adelicIdeal (codiff F) := by
    refine (mem_adelicIdeal_iff codiff_ne_zero).2 fun w => (hx1 w).trans ?_
    have := FractionalIdeal.count_mono F w (one_ne_zero (α := FractionalIdeal (𝓞 F)⁰ F))
      (one_le_codiff (F := F))
    rw [FractionalIdeal.count_one] at this
    rw [← exp_zero, exp_le_exp]
    omega
  have hxc : algebraMap F (Af F) x ∈ adelicIdeal (codiff F) := by
    have := sub_mem hmem hle
    rwa [sub_sub_cancel] at this
  refine ⟨x, (algebraMap_mem_adelicIdeal codiff_ne_zero x).1 hxc, ?_⟩
  have h2 := hx1 v
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  convert h2 using 2
  change c - _ = evalV F v (α - algebraMap F (Af F) x)
  rw [map_sub, hα, evalV_singleFin_self]
  rfl
end GlobalTheory.LatSelfDualAll
