-- Prove2me | Theorems.hex_25.hex_be.Thm_DiscreteGroups_sglob_DzType_diag_conj_apply
-- name    : DiscreteGroups.sglob.DzType.diag_conj_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:08:07.513642+00:00
-- url     : https://prove2.me/theorems/25bea8d9-8aee-41b0-8559-db57e5f5e1d3
-- title:
--   Dz Type: diag conj apply
-- statement:
--   The Dz Type construction uses the diag conj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenCpt.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenCpt.lean#L56-L60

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

theorem DiscreteGroups.sglob.DzType.diag_conj_apply (t : Fin m → kˣ) (g : GL (Fin m) k) (i j : Fin m) :
    ((diagT k (Fin m) t * g * (diagT k (Fin m) t)⁻¹ : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) i j =
      (t i : k) * (g : Matrix (Fin m) (Fin m) k) i j * ((t j)⁻¹ : kˣ) := by sorry
