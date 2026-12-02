-- Prove2me | Theorems.hex_09.hex_39.Thm_PositivityTheory_RgHe3_CasimirAdjoint_ent
-- name    : PositivityTheory.RgHe3.CasimirAdjoint.ent
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:14:16.813963+00:00
-- url     : https://prove2.me/theorems/09397218-38c7-5d93-8707-c0d44ddcb320
-- title:
--   Casimir Adjoint: ent
-- statement:
--   The Casimir Adjoint construction uses the ent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/CasimirAdjoint/CasimirAdjointHolds.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/CasimirAdjoint/CasimirAdjointHolds.lean#L13-L15

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_2b.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_CasimirAdjoint_CasimirAdjointHolds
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
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.CasimirAdjoint

theorem PositivityTheory.RgHe3.CasimirAdjoint.ent {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) (a b c d : Fin n) :
    (g * Matrix.single a b (1 : ℂ) * g⁻¹ : Matrix (Fin n) (Fin n) ℂ) c d = g c a * g⁻¹ b d := by sorry
