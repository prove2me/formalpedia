-- Prove2me | Theorems.hex_0f.hex_b2.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_hAt_subst
-- name    : Formalism.L2.FormalSeriesBounds.SelfConjCharts.hAt_subst
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:42:10.07603+00:00
-- url     : https://prove2.me/theorems/0fb207de-972d-5e9e-9985-93843edd9fd3
-- title:
--   Self Conj Charts: h At subst
-- statement:
--   The Self Conj Charts construction uses the h At subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/GenIntSPsubst.lean#L146-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/GenIntSPsubst.lean#L146-L162

import Definitions.hex_be.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_PowerSeriesFrobeniusCongruence
import Definitions.hex_87.hex_b2.Def_Formalism_LocalToGlobal_CharacterGerms_SubstSubst
import Definitions.hex_54.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_GenIntSPsubst
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.SelfConjCharts
variable {C : Type} [Field C]
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]

theorem Formalism.L2.FormalSeriesBounds.SelfConjCharts.hAt_subst (X : RawChart C d I κ) {τ ρ : Type} [Finite τ] {c b : κ → MvPowerSeries τ C}
    (hc : ∀ i, MvPowerSeries.constantCoeff (c i) = 0) (hb : ∀ i, MvPowerSeries.constantCoeff (b i) = 0)
    {Φ : τ → MvPowerSeries ρ C} (hΦ : ∀ s, MvPowerSeries.constantCoeff (Φ s) = 0) :
    MvPowerSeries.subst Φ (hAt X c b) =
      hAt X (fun i => MvPowerSeries.subst Φ (c i)) (fun i => MvPowerSeries.subst Φ (b i)) := by sorry
