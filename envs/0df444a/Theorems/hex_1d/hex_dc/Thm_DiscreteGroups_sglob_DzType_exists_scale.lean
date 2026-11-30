-- Prove2me | Theorems.hex_1d.hex_dc.Thm_DiscreteGroups_sglob_DzType_exists_scale
-- name    : DiscreteGroups.sglob.DzType.exists_scale
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:08:06.678302+00:00
-- url     : https://prove2.me/theorems/1ddce1cb-5c4f-57d3-a56d-ba1475631c37
-- title:
--   Dz Type: exists scale
-- statement:
--   The Dz Type construction uses the exists scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenCpt.lean#L12-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenCpt.lean#L12-L39

import Mathlib
import Definitions.hex_3e.hex_e7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenMat
import Definitions.hex_48.hex_16.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenCpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}

theorem DiscreteGroups.sglob.DzType.exists_scale (X : Finset k) :
    ∃ t : kˣ, valuation k (t : k) ≤ 1 ∧ ∀ x ∈ X, valuation k ((t : k) * x) ≤ 1 := by sorry
