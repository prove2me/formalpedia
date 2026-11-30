-- Prove2me | solution 1 for GlobalTheory.T.GLSchemeSubmodule_stable_under_row_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:37:20.022928+00:00
-- url     : https://prove2.me/submissions/c49e4d66-a480-483c-b741-c1af50478816

import Mathlib
import Definitions.hex_df.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GLSchemeSubmoduleStableUnderRowPerm
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_37.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GLSchemeSubmoduleStableUnderRowPermStatement
import Theorems.hex_c7.hex_a7.Thm_GlobalTheory_AlcPerm_perm_stable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] (N : ℕ) (lam : DomWeight N) (M : Submodule k (MvPolynomial (Fin N × Fin N) k)), GlobalTheory.Published.IsGLSubmodule k N lam M → ∀ σ : Equiv.Perm (Fin N), ∀ f ∈ M, rename (fun v : Fin N × Fin N => (σ v.1, v.2)) f ∈ M := by
  first | exact @GlobalTheory.AlcPerm.perm_stable | exact GlobalTheory.AlcPerm.perm_stable | (intros; apply GlobalTheory.AlcPerm.perm_stable <;> assumption)
end _root_.GlobalTheory.T
