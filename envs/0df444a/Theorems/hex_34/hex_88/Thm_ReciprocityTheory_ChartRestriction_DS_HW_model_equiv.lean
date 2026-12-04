-- Prove2me | Theorems.hex_34.hex_88.Thm_ReciprocityTheory_ChartRestriction_DS_HW_model_equiv
-- name    : ReciprocityTheory.ChartRestriction.DS.HW.model_equiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:03:41.849227+00:00
-- url     : https://prove2.me/theorems/348811fe-0a51-5aee-9f59-8bb04ea75003
-- title:
--   HW: model equiv
-- statement:
--   The HW construction uses the model equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/BranchModel.lean#L207-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/BranchModel.lean#L207-L215

import Definitions.hex_2f.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ModelIso
import Definitions.hex_00.hex_69.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PolyCoef
import Definitions.hex_ad.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryDense
import Definitions.hex_70.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_BranchModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open Formalism.BasicNotions PI.UpqRep

theorem ReciprocityTheory.ChartRestriction.DS.HW.model_equiv (N : ℕ) (Λ : Fin N → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Matrix (Fin N) (Fin N) ℂ → (H →L[ℂ] H)) (S : Submodule ℂ H)
    (hU : IsURepOn (Kset (allPos N)) σ) (hK : IsKTypeOf (allPos N) σ Λ S) :
    ∃ lam : DomWeight N, (∀ a, Λ a = ((lam.w a : ℤ) : ℝ)) ∧
      ∃ e : S ≃ₗ[ℂ] nablaSq ℂ N lam,
        ∀ (g : GL (Fin N) ℂ) (hg : (g : Matrix (Fin N) (Fin N) ℂ) ∈ Kset (allPos N)) (x : S),
          ((e ⟨σ g x, hK.2.1 _ hg _ x.2⟩ : nablaSq ℂ N lam) : MvPolynomial (Fin N × Fin N) ℂ) =
            sqAct ℂ N lam g (e x) := by sorry
