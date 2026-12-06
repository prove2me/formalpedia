-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.HeightGrowth.supp_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:09:02.848895+00:00
-- url     : https://prove2.me/submissions/0c89c86c-703a-4768-a303-c8e34d7b3740

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_6f.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_OnlyIsotropic
import Definitions.hex_79.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_LeftInv
import Definitions.hex_bb.hex_94.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Counting
import Definitions.hex_dd.hex_b7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PGrowth
import Theorems.hex_4b.hex_78.Thm_PositivityTheory_Rg_BcB_CG_HeightGrowth_posLog_eq_zero_of_le_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.HeightGrowth
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.CG.HeightGrowth
theorem _root_.solution {n : ℕ} (A : Matrix (Fin n) (Fin n) (Ad E)) :
    (Function.support fun w : HeightOneSpectrum (𝓞 E) =>
      Real.posLog (⨆ p : Fin n × Fin n, ‖cW w (A p.1 p.2)‖)).Finite := by
  have hev : ∀ p : Fin n × Fin n, ∀ᶠ w in Filter.cofinite, ‖cW w (A p.1 p.2)‖ ≤ 1 := by
    intro p
    filter_upwards [RestrictedProduct.eventually _ _ (pFin E (A p.1 p.2))] with w hw
    have e : cW w (A p.1 p.2) = (pFin E (A p.1 p.2)) w := rfl
    rw [e, FinitePlace.norm_def, NNReal.coe_le_one,
      WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal w)]
    exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 E) E w).1 hw
  have hall : ∀ᶠ w in Filter.cofinite, ∀ p : Fin n × Fin n, ‖cW w (A p.1 p.2)‖ ≤ 1 :=
    Filter.eventually_all.2 hev
  refine (Filter.eventually_cofinite.1 hall).subset fun w hw => ?_
  intro h
  exact hw (posLog_eq_zero_of_le_one (Real.iSup_nonneg fun _ => norm_nonneg _)
    (Real.iSup_le h zero_le_one))
end PositivityTheory.Rg.BcB.CG.HeightGrowth
