-- Prove2me | Theorems.hex_39.hex_d1.Thm_ModelDimension_Near_eventually_ne
-- name    : ModelDimension.Near.eventually_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:23:28.555847+00:00
-- url     : https://prove2.me/theorems/39d19f2b-6c85-46ed-b6c2-970aab66859b
-- title:
--   Near: eventually ne
-- statement:
--   The Near construction uses the eventually ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsLeftInv.lean#L315-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsLeftInv.lean#L315-L318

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

theorem ModelDimension.Near.eventually_ne {h : S} (hh : ψ h ≠ 0) : ∀ᶠ ψ' in closeF V ψ, ψ' h ≠ 0 := by sorry
