-- Prove2me | Theorems.hex_3b.hex_2e.Thm_GlobalTheory_Orb_FubiniQuot_quotInt_prod_eq_zero
-- name    : GlobalTheory.Orb.FubiniQuot.quotInt_prod_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:46:43.291885+00:00
-- url     : https://prove2.me/theorems/3b2e4ca4-3b2a-5762-8ecd-2aa27c53348e
-- title:
--   Fubini Quot: quot Int prod eq zero
-- statement:
--   The Fubini Quot construction uses the quot Int prod eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/QuotientMeasureFibration.lean#L30-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/QuotientMeasureFibration.lean#L30-L98

import Mathlib
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
import Definitions.hex_92.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasOrbIntTensorOfHasOrbInt
import Definitions.hex_50.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientMeasureFibration
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_cf.hex_73.Thm_GlobalTheory_Orb_HasOrbInt_prod
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.Orb GlobalTheory.Orb.FubiniQuot
variable {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [SecondCountableTopology A]
  [LocallyCompactSpace A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
  [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [SecondCountableTopology B]
  [LocallyCompactSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]

theorem GlobalTheory.Orb.FubiniQuot.quotInt_prod_eq_zero {TA : Subgroup A} {TB : Subgroup B} {U : Subgroup (A × B)}
    (hU : ∀ x, x ∈ U ↔ x.1 ∈ TA ∧ x.2 ∈ TB) (hA : IsClosed (TA : Set A)) (hB : IsClosed (TB : Set B))
    (da : Measure A) [da.IsHaarMeasure] (db : Measure B) [db.IsHaarMeasure]
    (ds : Measure TA) [ds.IsHaarMeasure] [ds.IsMulRightInvariant]
    (dr : Measure TB) [dr.IsHaarMeasure] [dr.IsMulRightInvariant]
    (φ : A × B → ℂ) (hi : LeftInv U φ)
    (hint : Integrable (descend U φ) (quotMeas U ((ds.prod dr).map (prodSub hU)) (da.prod db)))
    (h0 : ∀ b, quotInt TA ds da (fun a => φ (a, b)) = 0) :
    quotInt U ((ds.prod dr).map (prodSub hU)) (da.prod db) φ = 0 := by sorry
