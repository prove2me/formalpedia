-- Prove2me | Theorems.hex_43.hex_0b.Thm_PI_OrbJet_AU_prod_monomial_one
-- name    : PI.OrbJet.AU.prod_monomial_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:47:32.892701+00:00
-- url     : https://prove2.me/theorems/430b1153-964f-5f08-b8ae-af3c9ee2cb3e
-- title:
--   AU: prod monomial one
-- statement:
--   The AU construction uses the prod monomial one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetDegreeBound/ProdMonomialOne.lean#L121-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetDegreeBound/ProdMonomialOne.lean#L121-L126

import Definitions.hex_5e.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_JetTdegEqDegree
import Definitions.hex_7a.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_ProdMonomialOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.OrbJet PI.OrbJet.AU
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries Finsupp PI.OrbJet PI.OrbJet.OrbW PI.OrbShared
variable (D : D7) (p : ℕ) [Fact p.Prime]

theorem PI.OrbJet.AU.prod_monomial_one {σ ι : Type*} (s : Finset ι) (g : ι → σ →₀ ℕ) :
    (∏ i ∈ s, (monomial (g i) (1 : ℂ_[p]) : MvPowerSeries σ ℂ_[p])) = monomial (∑ i ∈ s, g i) 1 := by sorry
