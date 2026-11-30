-- Prove2me | Theorems.hex_1e.hex_99.Thm_ModelDimension_Near_Tend_cong
-- name    : ModelDimension.Near.Tend.cong
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:51:49.573245+00:00
-- url     : https://prove2.me/theorems/1e991705-1c7c-4683-8a9b-35a1d19ba63e
-- title:
--   Tend: cong
-- statement:
--   The Tend construction uses the cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsLeftInv.lean#L350-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsLeftInv.lean#L350-L368

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_e4.hex_f2.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsLeftInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open Formalism.L2.Pj Filter Topology
variable (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {K : Type} [Field K] [Algebra V K]
  [IsFractionRing V K] {S : Type} [CommRing S] (ψ : S →+* K)
variable {V ψ}

theorem ModelDimension.Near.Tend.cong {a : (S →+* K) → K} {b : V} (h : Tend V ψ a (algebraMap V K b)) :
    ∀ᶠ ψ' in closeF V ψ, ∃ b' : V, algebraMap V K b' = a ψ' ∧ b' - b ∈ IsLocalRing.maximalIdeal V := by sorry
