-- Prove2me | Theorems.hex_11.hex_e2.Thm_CrystallineSemistableComparison_Pb_Kap_tr_comp
-- name    : CrystallineSemistableComparison.Pb.Kap.tr_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:43:46.911493+00:00
-- url     : https://prove2.me/theorems/11e2c8ef-2635-58e5-a18b-92437785bef3
-- title:
--   Kap: tr comp
-- statement:
--   The Kap construction uses the tr comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/RhoActionCup/RHofTrGen.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/RhoActionCup/RHofTrGen.lean#L18-L26

import Mathlib
import Definitions.hex_b4.hex_09.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RhoFirstChernLaw
import Definitions.hex_dd.hex_8f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_CoefficientReductionFirstChernClassTateTwist
import Definitions.hex_40.hex_a6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_RHofTrSurj
import Definitions.hex_10.hex_ff.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RhoActionCup_RHofTrGen
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem CrystallineSemistableComparison.Pb.Kap.tr_comp {m : ℕ} {L : Lev (per l K) m} {n : ℕ}
    (d₁ : RedIn (B.DD false (PAlg.base l) (n + 1)) (B.κb (okToOC l K) false (n + 1)) L.γ l (n + 1))
    (d₂ : RedIn (B.DD false (PAlg.base l) n) (B.κb (okToOC l K) false n) L.γ l n)
    (h₁ : ∀ c : Acris l, d₁.ρ ((PAlg.base l).cris (n + 1) c) = Ideal.Quotient.mk _ (L.lam c))
    (h₂ : ∀ c : Acris l, d₂.ρ ((PAlg.base l).cris n c) = Ideal.Quotient.mk _ (L.lam c)) (x : (PAlg.base l).Acr (n + 1)) :
    d₂.ρ ((PAlg.base l).red n.le_succ x) = lnMap (RingHom.id L.A) l n.le_succ (d₁.ρ x) := by sorry
