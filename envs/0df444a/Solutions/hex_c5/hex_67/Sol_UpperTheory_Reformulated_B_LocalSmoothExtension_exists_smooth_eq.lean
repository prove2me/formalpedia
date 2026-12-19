-- Prove2me | solution 1 for UpperTheory.Reformulated.B.LocalSmoothExtension.exists_smooth_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:43:29.762016+00:00
-- url     : https://prove2.me/submissions/b36f7111-69bb-4461-a8db-a622a3659234

import Mathlib
import Definitions.hex_99.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_ShiftOf
import Definitions.hex_c9.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumPermOfNotInjective
import Definitions.hex_0a.hex_17.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AbsoluteValueAlt
import Definitions.hex_6b.hex_35.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TowerBaseChange
import Theorems.hex_d5.hex_37.Thm_UpperTheory_Reformulated_B_ContDiffOnLocalExtension_abs
import Theorems.hex_98.hex_41.Thm_UpperTheory_Reformulated_B_Gr23_abs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.LocalSmoothExtension
theorem _root_.solution : ∀ {K : Type} [Field K] [NumberField K] {n : ℕ}
    {U : Set (GlobalTheory.CuspRep.Lie K n)}, IsOpen U →
    ∀ {F : GlobalTheory.CuspRep.Lie K n → ℂ}, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F U →
    ∀ {x : GlobalTheory.CuspRep.Lie K n}, x ∈ U →
      ∃ G : GlobalTheory.CuspRep.Lie K n → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G ∧ G =ᶠ[nhds x] F := by
  intro K _ _ n U hU F hF x hx
  exact UpperTheory.Reformulated.B.ContDiffOnLocalExtension.abs hU hF hx
end UpperTheory.Reformulated.B.LocalSmoothExtension
