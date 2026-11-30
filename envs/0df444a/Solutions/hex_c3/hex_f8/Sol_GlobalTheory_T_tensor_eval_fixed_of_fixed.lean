-- Prove2me | solution 1 for GlobalTheory.T.tensor_eval_fixed_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:12:01.231549+00:00
-- url     : https://prove2.me/submissions/1deb2d35-e367-4c66-9fcc-6610d5820fff

import Mathlib
import Definitions.hex_06.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorEvalFixedOfFixed
import Mathlib
import Definitions.hex_8b.hex_43.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_PsiApply
import Definitions.hex_e1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorEvalFixedOfFixedStatement
import Theorems.hex_f8.hex_bf.Thm_GlobalTheory_CompanionTheory_FrobFix_extension_fixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.Pb.Psi
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {W C₀ : Type} [CommRing W] [CommRing C₀] {K₀ : Type} [Field K₀] [Algebra W K₀] {L : Type 1} [AddCommGroup L] [Module W L] (k : K₀ →+* C₀) {B : Type} [Field B] [IsFractionRing W K₀] (ι : C₀ →+* B) (σB : B →+* B) (h : L →+ B) (E : K₀ ⊗[W] L →+ B), (∀ x y, E (x ⊗ₜ y) = ι (k x) * h y) → (∀ w, σB (ι (k (algebraMap W K₀ w))) = ι (k (algebraMap W K₀ w))) → (∀ y, σB (h y) = h y) → ∀ v : K₀ ⊗[W] L, σB (E v) = E v := by
  first | exact @GlobalTheory.CompanionTheory.FrobFix.extension_fixed | exact GlobalTheory.CompanionTheory.FrobFix.extension_fixed | (intros; apply GlobalTheory.CompanionTheory.FrobFix.extension_fixed <;> assumption)
end _root_.GlobalTheory.T
