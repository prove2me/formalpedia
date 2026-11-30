-- Prove2me | Theorems.hex_0b.hex_25.Thm_CrystallineSemistableComparison_AdicCoh_tmul_eq_smul_toV
-- name    : CrystallineSemistableComparison.AdicCoh.tmul_eq_smul_toV
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:49:14.823765+00:00
-- url     : https://prove2.me/theorems/0b253fa3-cc0d-5881-9c83-930d103b260c
-- title:
--   Adic Coh: tmul eq smul to V
-- statement:
--   The Adic Coh construction uses the tmul eq smul to V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/TmulEqSmulToV.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/TmulEqSmulToV.lean#L28-L30

import Mathlib
import Definitions.hex_58.hex_33.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_CupLZeroRight
import Definitions.hex_df.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowMonoTors
import Definitions.hex_45.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_TmulEqSmulToV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.AdicCoh
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem CrystallineSemistableComparison.AdicCoh.tmul_eq_smul_toV (M : Model l K) (n : ℕ) (c : ℚ_[l]) (x : M.T n) :
    (c ⊗ₜ[ℤ_[l]] (show Hl l M.spc n 0 from x) : M.V n) = c • M.toV n x := by sorry
