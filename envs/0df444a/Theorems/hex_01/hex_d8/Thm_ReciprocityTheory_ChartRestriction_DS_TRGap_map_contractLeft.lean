-- Prove2me | Theorems.hex_01.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_map_contractLeft
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.map_contractLeft
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:43:13.242995+00:00
-- url     : https://prove2.me/theorems/01d83cd6-0a06-5cd1-95e5-db7ae823d2e9
-- title:
--   TRGap: map contract Left
-- statement:
--   The TRGap construction uses the map contract Left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdMatConjTranspose.lean#L82-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdMatConjTranspose.lean#L82-L91

import Definitions.hex_d2.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_IsPhysSet
import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.map_contractLeft {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (f : M →ₗ[ℂ] N) (d : Module.Dual ℂ N) (x : ExteriorAlgebra ℂ M) :
    ExteriorAlgebra.map f (CliffordAlgebra.contractLeft (d ∘ₗ f) x) =
      CliffordAlgebra.contractLeft d (ExteriorAlgebra.map f x) := by sorry
