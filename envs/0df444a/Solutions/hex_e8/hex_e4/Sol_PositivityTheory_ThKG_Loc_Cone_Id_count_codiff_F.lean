-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.Id.count_codiff_F
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:15:21.980353+00:00
-- url     : https://prove2.me/submissions/3b6c5887-1f75-4fd3-b66c-9b45abe53afc

import Definitions.hex_3b.hex_71.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealA
import Definitions.hex_e1.hex_a8.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealB
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_dd.hex_c4.Thm_GlobalTheory_PsiNontriv_isStd_fin_rat
import Theorems.hex_bd.hex_54.Thm_GlobalTheory_SplitUnram_mem_adelicIdeal_codiff_iff
import Theorems.hex_cf.hex_82.Thm_GlobalTheory_StdDual_codiff_ne_zero
import Theorems.hex_a3.hex_e1.Thm_GlobalTheory_StdDual_mem_adelicIdeal_codiff_iff
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Id
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes WithZero
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Idele
open Formalism.L2.Host (IsUnitAt IsUnifAt atFin unif unif_spec)
open FractionalIdeal (count)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open GlobalTheory.StdDual (codiff codiff_ne_zero)
namespace PositivityTheory.ThKG.Loc.Cone.Id
theorem _root_.solution {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) {v : Pl F} (h : PsiUnr ψ v) : count F v (codiff F) = 0 := by
  obtain ⟨t, ht, et⟩ := exists_mem_valuation_eq (codiff_ne_zero (F := F)) v
  have h1 : algebraMap F (Fv F v) t ∈ v.adicCompletionIntegers F := (h _).1 fun y hy => by
    have hm : singleFin v (algebraMap F (Fv F v) t * y) ∈ adelicIdeal (codiff F) := fun u => by
      by_cases hu : u = v
      · subst hu
        rw [show (singleFin u (algebraMap F (Fv F u) t * y)) u = _ from evalV_singleFin_self u _, mul_comm]
        exact (localIdeal u (codiff F)).smul_mem ⟨y, hy⟩ (Submodule.subset_span ⟨t, ht, rfl⟩)
      · rw [show (singleFin v (algebraMap F (Fv F v) t * y)) u = _ from evalV_singleFin_ne hu _]
        exact zero_mem _
    have := (GlobalTheory.SplitUnram.mem_adelicIdeal_codiff_iff hψ.1 (GlobalTheory.PsiNontriv.isStd_fin_rat hψ) _).1 hm 1 fun u => one_mem _
    rw [one_mul] at this
    exact this
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, valued_algebraMap, et, ← exp_zero, exp_le_exp] at h1
  have h2 := (mem_iff_valuation_le (codiff_ne_zero (F := F)) 1).1
    (FractionalIdeal.one_le_dual_one ℤ ℚ (FractionalIdeal.one_mem_one _)) v
  rw [map_one, ← exp_zero, exp_le_exp] at h2
  omega
end PositivityTheory.ThKG.Loc.Cone.Id
