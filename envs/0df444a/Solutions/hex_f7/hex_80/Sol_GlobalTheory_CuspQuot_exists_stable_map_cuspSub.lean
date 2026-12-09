-- Prove2me | solution 1 for GlobalTheory.CuspQuot.exists_stable_map_cuspSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T17:39:20.013595+00:00
-- url     : https://prove2.me/submissions/8042c654-178c-4d6c-bb9e-23dedd020746

import Mathlib
import Definitions.hex_50.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCuspImageOfSplitInvariant
import Definitions.hex_9f.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStableMapCuspSub
import Theorems.hex_a7.hex_dc.Thm_GlobalTheory_CuspQuot_exists_cuspSub_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
namespace GlobalTheory.CuspQuot
theorem _root_.solution : GlobalTheory.Published.CuspidalSpectrumGL → ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (d : ℕ) (f : GlobalTheory.CuspRep.Sm E d),
    GlobalTheory.CuspRep.IsCuspForm f → f ≠ 0 →
    ∃ (W : Submodule ℂ (GlobalTheory.CuspRep.Sm E d)) (τ : GlobalTheory.CuspRep.CuspSub E d) (p : GlobalTheory.CuspRep.Sm E d →ₗ[ℂ] τ.V),
      f ∈ W ∧ GlobalTheory.CuspRep.IsStable W ∧ p f ≠ 0 ∧
      ∀ (o : GlobalTheory.CuspRep.Op E d), ∀ g ∈ W, p (GlobalTheory.CuspRep.act o g) = τ.op o (p g) :=
  GlobalTheory.CuspQuot.exists_cuspSub_map
end GlobalTheory.CuspQuot
