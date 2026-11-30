-- Prove2me | solution 1 for GlobalTheory.Mem.RowsBundle.exists_count_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:14:12.075787+00:00
-- url     : https://prove2.me/submissions/3e31d9b6-5e7d-4f8b-8aa7-e703a8562497

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_06.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeStabiliserIsCompactIsOpen
import Definitions.hex_ac.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutomorphicInstanceExistsFundamentalDomain
import Definitions.hex_0c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRightTranslation
import Definitions.hex_0c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsWeakIntegralOfStronglyContinuous
import Definitions.hex_e8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCompleteDense
import Definitions.hex_20.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CharFnLocallyConstant
import Definitions.hex_73.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCountData
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3b.hex_e3.Thm_GlobalTheory_AutInst_exists_isRConvF_and_isRConv
import Theorems.hex_39.hex_8c.Thm_GlobalTheory_FundExists_exists_isFundDom
import Theorems.hex_6c.hex_4d.Thm_GlobalTheory_HilbTensorExists_exists_isHilbTensor
import Theorems.hex_83.hex_97.Thm_GlobalTheory_RightRegExists_exists_rightReg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev GlobalTheory.RowLev.Inhab NumberField Matrix
open scoped InnerProductSpace ComplexOrder Classical
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RowsBundle
namespace GlobalTheory.Mem.RowsBundle
theorem _root_.solution (I : AutInst) (H : InfinitePlace I.F → Type) [∀ v, NormedAddCommGroup (H v)]
    [∀ v, InnerProductSpace ℂ (H v)] (σ : ∀ v, Matrix (Fin I.n) (Fin I.n) ℂ → (H v →L[ℂ] H v))
    (μf : Measure I.Gf) [μf.IsHaarMeasure] [SigmaFinite μf] (e : I.Gf → ℂ)
    (hσ : ∀ v (x : Formalism.REAL.UJ (I.ε v)) a b, ⟪σ v (uMat x) a, σ v (uMat x) b⟫_ℂ = ⟪a, b⟫_ℂ)
    (he : Integrable e μf) :
    ∃ (fund : Set I.GA) (Hs : Type) (_ : NormedAddCommGroup Hs) (_ : InnerProductSpace ℂ Hs) (_ : CompleteSpace Hs)
      (σs : I.Ginf → (Hs →L[ℂ] Hs)) (tens : (∀ v, H v) → Hs) (R : I.GA → (I.L2 μf fund →L[ℂ] I.L2 μf fund))
      (Re : I.L2 μf fund →L[ℂ] I.L2 μf fund), I.IsFundDom (I.muA μf) fund ∧ I.IsHilbTensor σ σs tens ∧
      I.IsRightReg μf fund R ∧ I.IsRConvF μf fund R e Re := by
  obtain ⟨fund, hfund⟩ := GlobalTheory.FundExists.exists_isFundDom I μf
  obtain ⟨R, hR, -⟩ := GlobalTheory.RightRegExists.exists_rightReg I μf fund hfund
  obtain ⟨Hs, i1, i2, i3, σs, tens, htens⟩ := GlobalTheory.HilbTensorExists.exists_isHilbTensor I H σ hσ
  obtain ⟨Re, hRe⟩ := (GlobalTheory.AutInst_exists_isRConvF_and_isRConv I μf fund hfund R hR).1 e he
  exact ⟨fund, Hs, i1, i2, i3, σs, tens, R, Re, hfund, htens, hR, hRe⟩
end GlobalTheory.Mem.RowsBundle
