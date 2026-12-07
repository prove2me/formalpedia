-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.locOpEx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:32:05.573025+00:00
-- url     : https://prove2.me/submissions/b5696f7a-955a-43f8-8328-c4f39024d24b

import Definitions.hex_2d.hex_d2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_OmSch
import Definitions.hex_47.hex_1f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_StepNM
import Definitions.hex_88.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_StepW
import Definitions.hex_9b.hex_ae.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_NbarConj
import Definitions.hex_22.hex_06.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_Decomp
import Definitions.hex_ed.hex_44.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_Assemble
import Theorems.hex_9c.hex_b9.Thm_PositivityTheory_SiegelWeilFormula_RD_ok_of_conj
import Theorems.hex_9a.hex_c2.Thm_P2M_PositivityTheory_SiegelWeilFormula_herm_smul_one__bf1e1fd8fa55
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_98.hex_6b.Thm_GlobalTheory_IdemModTwo_SplitAt_decomp
import Theorems.hex_f2.hex_fe.Thm_GlobalTheory_LGrp_LeviDatum_decomp
import Theorems.hex_3c.hex_6a.Thm_P2M_PositivityTheory_SiegelWeilFormula_RD_nbar_conj__9aa155aa8a18
import Theorems.hex_88.hex_03.Thm_PositivityTheory_Rg_Sw_Glob_decomp
import Theorems.hex_3b.hex_eb.Thm_PositivityTheory_SiegelWeilFormula_RD_isLocOp_of_ok
import Theorems.hex_57.hex_8e.Thm_PositivityTheory_SiegelWeilFormula_RD_ok_mul
import Theorems.hex_f3.hex_07.Thm_PositivityTheory_SiegelWeilFormula_RD_ok_of_step
import Theorems.hex_64.hex_64.Thm_PositivityTheory_SiegelWeilFormula_RD_stepM
import Theorems.hex_53.hex_37.Thm_PositivityTheory_SiegelWeilFormula_RD_stepN
import Theorems.hex_66.hex_ba.Thm_PositivityTheory_SiegelWeilFormula_RD_stepW
import Theorems.hex_ef.hex_2e.Thm_PositivityTheory_SiegelWeilFormula_RD_step_comp
import Theorems.hex_99.hex_b7.Thm_PositivityTheory_SiegelWeilFormula_RD_w_four
import Theorems.hex_81.hex_1c.Thm_PositivityTheory_SiegelWeilFormula_SD_om_sch
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
open scoped Matrix Classical
open NumberField MeasureTheory GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula
theorem _root_.solution (hT : TAll) (hA : AuxiliaryPrimeFunction) : LocOpEx := by
  intro F E _ _ _ _ _ σ d R w
  refine ⟨_, R.isLocOp_of_ok w fun y => ?_⟩
  have hsch := d.om_sch
  obtain ⟨-, ⟨ε, w₀, hw₀, -⟩, -⟩ := hA F E σ d
  obtain ⟨C, s, B, -, hW⟩ := R.stepW w hT hA ε w₀ hw₀
  have okN : ∀ (y : GR d.n) (b : Matrix (Fin d.n) (Fin d.n) ℂ), bᴴ = b → mR y = nU b → R.OkY w y :=
    fun y b hb hy => R.ok_of_step w (R.stepN w hT y b hb hy)
  have okM : ∀ (y : GR d.n) (a : Matrix (Fin d.n) (Fin d.n) ℂ), IsUnit a.det → mR y = Glob.mM a → R.OkY w y := by
    intro y a ha hy
    obtain ⟨c, -, hc⟩ := R.stepM w hT y a ha hy
    exact R.ok_of_step w hc
  have okB : ∀ (y : GR d.n) (c : Matrix (Fin d.n) (Fin d.n) ℂ), cᴴ = c → mR y = Glob.nbar c → R.OkY w y := by
    intro y c hc hy
    obtain ⟨y', x, hx, hy', hrel⟩ := R.nbar_conj' w hw₀ y c hc hy
    have hW3 := R.step_comp w hsch (R.step_comp w hsch hW hW) hW
    exact R.ok_of_conj w hT hW3 hW (R.stepN w hT y' x hx hy') hrel (RD.w_four hw₀)
  obtain ⟨y1, y2, y3, y4, hy, ⟨t, ht⟩, ⟨c, hc, hc2⟩, ⟨a, ha, ha2⟩, ⟨b, hb, hb2⟩⟩ := PositivityTheory.Rg.Sw.Glob.decomp d.n y
  rw [hy]
  exact R.ok_mul w hsch (R.ok_mul w hsch (R.ok_mul w hsch (okN y1 _ (herm_smul_one' t) ht) (okB y2 c hc hc2))
    (okM y3 a ha ha2)) (okN y4 b hb hb2)
end PositivityTheory.SiegelWeilFormula
