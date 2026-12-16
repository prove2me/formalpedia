-- Prove2me | Theorems.hex_29.hex_4d.Thm_GlobalTheory_PolFan_exists_perm_append_cons
-- name    : GlobalTheory.PolFan.exists_perm_append_cons
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:15:36.122303+00:00
-- url     : https://prove2.me/theorems/294dabec-5d48-5122-b073-5860e5ac56ed
-- title:
--   Pol Fan: exists perm append cons
-- statement:
--   The Pol Fan construction uses the exists perm append cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarSubdivisionBarycentreCellNextStage.lean#L42-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarSubdivisionBarycentreCellNextStage.lean#L42-L75

import Mathlib
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_45.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionBarycentreCellNextStage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
noncomputable section
open GlobalTheory GlobalTheory.PolFan

theorem GlobalTheory.PolFan.exists_perm_append_cons {α : Type*} {p q : ℕ} (x : α) (f : Fin p → α) (g : Fin q → α) :
    ∃ e : Fin (p + (q + 1)) ≃ Fin (p + q + 1), ∀ i,
      Fin.append f (Fin.cons x g : Fin (q + 1) → α) i = (Fin.cons x (Fin.append f g) : Fin (p + q + 1) → α) (e i) := by sorry
