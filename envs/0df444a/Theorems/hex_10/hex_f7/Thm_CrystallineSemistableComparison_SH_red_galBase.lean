-- Prove2me | Theorems.hex_10.hex_f7.Thm_CrystallineSemistableComparison_SH_red_galBase
-- name    : CrystallineSemistableComparison.SH.red_galBase
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:38:22.469649+00:00
-- url     : https://prove2.me/theorems/10f74ab9-c0f7-5ed4-86b3-c3b15f48b947
-- title:
--   SH: red gal Base
-- statement:
--   The SH construction uses the red gal Base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/RedGalBase.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/RedGalBase.lean#L46-L48

import Mathlib
import Definitions.hex_80.hex_8c.Def_P2M_SchFnPtTw_f300f6c82fe8
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_ac.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_RedGalBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison
open CrystallineSemistableComparison.SH
open B PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l)

theorem CrystallineSemistableComparison.SH.red_galBase (σ : Gal(PadicAlgCl l/K)) (n : ℕ) (r : (base l).Acr (n + 1)) :
    (base l).red n.le_succ (galBase σ (n + 1) r) = galBase σ n ((base l).red n.le_succ r) := by sorry
