-- Prove2me | solution 1 for GlobalTheory.FlagHook.KapFormula.sum_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:17:28.783264+00:00
-- url     : https://prove2.me/submissions/0522c94d-0276-41ad-bdec-3b6cd57f1b21

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_ae.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCoefficientFormulaStatement
import Definitions.hex_f6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeVandermondeStatement
import Definitions.hex_b2.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumStatement
import Definitions.hex_71.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumOtherStatement
import Definitions.hex_9d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaFormulaHookSchur
import Theorems.hex_7b.hex_bf.Thm_GlobalTheory_FlagHook_KapFormula_sum_rho
import Theorems.hex_1d.hex_58.Thm_GlobalTheory_FlagHook_KapFormula_sum_hookRho
import Theorems.hex_7c.hex_7f.Thm_GlobalTheory_FlagHook_Degree_sum_rho


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHook GlobalTheory.FlagHook.KapFormula
namespace GlobalTheory.FlagHook.KapFormula
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (N k r : ℕ) (τ : ι) (hr : r < k)
    (hk : k ≤ N) :
    ∑ t : ι, ∑ c, (if t = τ then hookRho N k r else rho N) c = dimFl ι N + k := by
  have : ∀ t : ι, ∑ c, (if t = τ then hookRho N k r else rho N) c
      = N * (N - 1) / 2 + if t = τ then k else 0 := by
    intro t
    split_ifs
    · exact sum_hookRho N k r hr hk
    · simpa using sum_rho N
  simp only [this, Finset.sum_add_distrib]
  simp [dimFl]
end GlobalTheory.FlagHook.KapFormula
