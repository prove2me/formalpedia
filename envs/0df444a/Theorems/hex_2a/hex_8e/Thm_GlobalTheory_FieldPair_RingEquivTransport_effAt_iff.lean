-- Prove2me | Theorems.hex_2a.hex_8e.Thm_GlobalTheory_FieldPair_RingEquivTransport_effAt_iff
-- name    : GlobalTheory.FieldPair.RingEquivTransport.effAt_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:53:39.384439+00:00
-- url     : https://prove2.me/theorems/2a8ee800-a3c2-5d27-887f-d02da29ce5d0
-- title:
--   Ring Equiv Transport: eff At iff
-- statement:
--   The Ring Equiv Transport construction uses the eff At iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingEquivTransportsVarietyPairData.lean#L224-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingEquivTransportsVarietyPairData.lean#L224-L234

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_51.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingEquivTransportsVarietyPairData
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_fe.hex_4e.Thm_GlobalTheory_FieldPair_Place_ext
import Theorems.hex_b6.hex_83.Thm_GlobalTheory_TopForm_IsFreeGen_formMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.RingEquivTransport
variable {k K K' : Type} [Field k] [Field K] [Field K']
variable {c : k →+* K} {c' : k →+* K'} (e : K ≃+* K') (he : ∀ a, e (c a) = c' a)

theorem GlobalTheory.FieldPair.RingEquivTransport.effAt_iff {n : ℕ} (R : Subring K) (η : Forms c n) (φ : K →₀ ℚ) :
    EffAt c n R η φ ↔ EffAt c' n (R.map e.toRingHom) (TopForm.formMap n e.toRingHom (RingHom.ext he) η)
      (Finsupp.mapDomain e φ) := by sorry
