-- Prove2me | Theorems.hex_16.hex_b4.Thm_GlobalTheory_Published_ThetaRationalInvariance_exists_datum
-- name    : GlobalTheory.Published.ThetaRationalInvariance.exists_datum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:58:38.261259+00:00
-- url     : https://prove2.me/theorems/16b40c12-5e07-50d4-8e1a-5e0f8c6f25c9
-- title:
--   Theta Rational Invariance: exists datum
-- statement:
--   The Theta Rational Invariance construction uses the exists datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GlobalTheta/ThetaRationalInvarianceHolds.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GlobalTheta/ThetaRationalInvarianceHolds.lean#L34-L39

import Mathlib
import Definitions.hex_db.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertPrimeOrderParitySignRadicalIntegralForm
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsWeilOfVacuum
import Definitions.hex_7a.hex_43.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_ThetaRationalInvarianceHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open scoped BigOperators
open GlobalTheory GlobalTheory.Published

theorem GlobalTheory.Published.ThetaRationalInvariance.exists_datum (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (hc : Crv D cc δ) (N N' : ℕ)
    (hN : Even N) (hN' : Even N') (e0 : VC D N N' → ℂ) (he : e0 ∈ Th D (tor0 D cc δ) (stdL D N) (stdL D N'))
    (h0 : e0 ≠ 0) (χ : HeckeU D N) (χ' : HeckeU D N') :
    ∃ W : WeilO D cc δ N N' e0, W.chV = χ ∧ W.chV' = χ' := by sorry
