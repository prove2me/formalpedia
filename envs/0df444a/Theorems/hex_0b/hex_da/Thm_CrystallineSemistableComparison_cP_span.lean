-- Prove2me | Theorems.hex_0b.hex_da.Thm_CrystallineSemistableComparison_cP_span
-- name    : CrystallineSemistableComparison.cP_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:52:01.356762+00:00
-- url     : https://prove2.me/theorems/0bdaecc5-4712-5377-ba19-458144979be3
-- title:
--   Crystalline Semistable Comparison: c P span
-- statement:
--   The Crystalline Semistable Comparison construction uses the c P span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/GammaIndependence/PrepairingEtaleValue.lean#L186-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/GammaIndependence/PrepairingEtaleValue.lean#L186-L243

import Mathlib
import Definitions.hex_d5.hex_38.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AbsProps
import Definitions.hex_dc.hex_82.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_GammaKey
import Definitions.hex_83.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullRId
import Definitions.hex_c6.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullTId
import Definitions.hex_a8.hex_fc.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PrepairingEtaleValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable {R : Per l K} {G : Model l K → Prop} {D : Dat R} (hF : R.Facts) (hL : D.Laws G) (E : EMap G D)
  (β : BMap G D) (κ : PMap G D)

theorem CrystallineSemistableComparison.cP_span {M : Model l K} (hM : G M) (G' : Model l K → Prop) (S : Subring R.B) (ht : (R.tB)⁻¹ ∈ S)
    (hq : ∀ z, R.q z ∈ S) (hS : D.Span G' S) (hM' : G' M) (n : ℕ) :
    ∃ (r : ℕ) (w : Fin r → Module.Dual K (HdR M.q n) → R.B), (∀ i φ (σ : K.fixingSubgroup), R.σ σ (w i φ) = w i φ) ∧
      ∀ v, ∃ b : Fin r → R.B, (∀ i, b i ∈ S) ∧ ∀ φ, cP hF hL E β κ M n v φ = ∑ i, b i * w i φ := by sorry
