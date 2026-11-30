-- Prove2me | Theorems.hex_41.hex_24.Thm_DiscreteGroups_sglob_LConvKir_decomp
-- name    : DiscreteGroups.sglob.LConvKir.decomp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:32:23.207131+00:00
-- url     : https://prove2.me/theorems/412471df-3209-5fd9-8317-5785b91690d9
-- title:
--   LConv Kir: decomp
-- statement:
--   The LConv Kir construction uses the decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/InHCorner.lean#L48-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/InHCorner.lean#L48-L76

import Mathlib
import Definitions.hex_3d.hex_4f.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvKirA
import Definitions.hex_bc.hex_65.Def_Development_DiscreteGroups_GlobalIrreducibility_InHCorner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvKir
variable {k : Type} [Field k] {m : ℕ}

theorem DiscreteGroups.sglob.LConvKir.decomp (j : ℕ) (hj : j < m + 1) (M : GL (Fin (m + 1)) k) (hM : InH (j + 1) M)
    (hrow : ∀ q, (M : Matrix (Fin (m + 1)) (Fin (m + 1)) k) ⟨j, hj⟩ q = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) k) ⟨j, hj⟩ q) :
    ∃ y h, InH j h ∧ M = U ⟨j, hj⟩ y * h := by sorry
