-- Prove2me | solution 1 for GlobalTheory.T.mixed_dbar_partial_commutation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:58:10.937493+00:00
-- url     : https://prove2.me/submissions/ef758918-9bd3-47b3-8e40-985e790dc50b

import Mathlib
import Definitions.hex_c6.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedDbarPartialCommutation
import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
import Definitions.hex_5a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedDbarPartialCommutationStatement
import Theorems.hex_0a.hex_28.Thm_GlobalTheory_TorsionForm_FlatAcyc_Cross_dbarF_dbarAdjF_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} (G : Matrix (Fin g) (Fin g) ℂ) (ψ : (Fin g → ℂ) → ℂ)
    (f : (Fin g → ℂ) → Ext (0 + 0 + g)) (hf : Differentiable ℝ f) (hψ : Differentiable ℝ ψ)
    (hf01 : ∀ v, Differentiable ℝ (fun z => d01 f z v)) (hf10 : ∀ v, Differentiable ℝ (fun z => d10 f z v))
    (hψ10 : ∀ v, Differentiable ℝ (fun z => d10 ψ z v))
    (hmix : ∀ z v w, d01 (fun z' => d10 f z' v) z w = d10 (fun z' => d01 f z' w) z v)
    (z : Fin g → ℂ),
    dbarF (dbarAdjF G ψ f) z + dbarAdjF G ψ (dbarF f) z =
      -(∑ a, ∑ c, G a c • (d10 (fun z' => d01 f z' (ev c)) z (ev a) + d10 ψ z (ev a) • d01 f z (ev c))) -
      ∑ a, ∑ c, ∑ d, (G a c * d01 (fun z' => d10 ψ z' (ev a)) z (ev d)) •
        wedge (dzb 0 d) (contr (dzb 0 c) (f z)) := by
  first | exact @GlobalTheory.TorsionForm.FlatAcyc.Cross.dbarF_dbarAdjF_add | exact GlobalTheory.TorsionForm.FlatAcyc.Cross.dbarF_dbarAdjF_add | (intros; apply GlobalTheory.TorsionForm.FlatAcyc.Cross.dbarF_dbarAdjF_add <;> assumption)
end _root_.GlobalTheory.T
