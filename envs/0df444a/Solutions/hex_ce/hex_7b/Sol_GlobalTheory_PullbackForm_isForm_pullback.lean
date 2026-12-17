-- Prove2me | solution 1 for GlobalTheory.PullbackForm.isForm_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:42:12.254256+00:00
-- url     : https://prove2.me/submissions/29cbf32d-e359-40a6-979b-83d07a094e06

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_52.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnReprPullbackComplexFormFderivStatement
import Definitions.hex_40.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackComplexFormsLinearMapCompStatement
import Definitions.hex_b9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasPullbackEqChartExpressionStatement
import Definitions.hex_3d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormPullbackHolomorphic
import Theorems.hex_39.hex_24.Thm_GlobalTheory_PullbackForm_smooth_pullback
import Theorems.hex_d2.hex_1b.Thm_GlobalTheory_PullbackForm_compat_pullback
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.CxForm GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff ComplexConjugate Topology
open GlobalTheory GlobalTheory.PullbackForm
variable {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] {n n' : ℕ} {A : HolAtlas M n} {A' : HolAtlas M' n'}
namespace GlobalTheory.PullbackForm
theorem _root_.solution : ∀ (M M' : Type) [TopologicalSpace M] [TopologicalSpace M'] (n n' : ℕ) (A : HolAtlas M n)
    (A' : HolAtlas M' n') (f : M' → M) (α : A.Fld), A.IsHolo A' f → A.IsForm α → A'.IsForm (A.pullback A' f α) :=
  fun _ _ _ _ _ _ _ _ _ _ hf hα => ⟨smooth_pullback hf hα, compat_pullback hf hα⟩
end GlobalTheory.PullbackForm
