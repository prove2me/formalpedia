-- Prove2me | Theorems.hex_40.hex_51.Thm_CrystallineSemistableComparison_ExtV_ext_tmul
-- name    : CrystallineSemistableComparison.ExtV.ext_tmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:15:23.411373+00:00
-- url     : https://prove2.me/theorems/40514612-eff9-5c81-a35b-87976cedaa05
-- title:
--   Ext V: ext tmul
-- statement:
--   The Ext V construction uses the ext tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/GammaIndependence/PhiAbs.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/GammaIndependence/PhiAbs.lean#L77-L79

import Mathlib
import Definitions.hex_1e.hex_c9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PhiAbs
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
open TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.ExtV
variable {p : ℕ} [Fact p.Prime] {T Q C : Type*} [AddCommGroup T] [Module ℤ_[p] T] [AddCommGroup Q] [CommRing C]
  (ρ : ℚ_[p] →+* C) (g : T →+ (Q →+ C))
variable {ρ g}

theorem CrystallineSemistableComparison.ExtV.ext_tmul (hg : ∀ (r : ℤ_[p]) (v : T) (f : Q), g (r • v) f = ρ (algebraMap ℤ_[p] ℚ_[p] r) * g v f)
    (z : ℚ_[p]) (v : T) (f : Q) : ext ρ g hg (z ⊗ₜ v) f = ρ z * g v f := by sorry
