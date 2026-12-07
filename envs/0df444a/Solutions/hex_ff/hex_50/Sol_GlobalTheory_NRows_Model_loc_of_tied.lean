-- Prove2me | solution 1 for GlobalTheory.NRows.Model.loc_of_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:26:52.546791+00:00
-- url     : https://prove2.me/submissions/b06273c3-0913-474a-89b0-a9144e5a1a21

import Mathlib
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_8c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TPeriodInt
import Definitions.hex_6e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointCondOfDefinite
import Definitions.hex_5a.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnitaryRealisationReadingOfIdempotentActsViaLeve

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NRows GlobalTheory.NRows.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.RowCopy
namespace GlobalTheory.NRows.Model
theorem _root_.solution {hL : GlobalTheory.Published.LocalLanglandsGL} {D : D7} (T : Tied hL D) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
    (w : D.what₂.places.Pl) (hw : D.what₂.muAt w ≠ D.what₂.mu0) [Nontrivial (T.P.H.cover.B.V j w)] :
    ∃ i : D.nd.Loc, D.nd.j i = j ∧ D.nd.w i = w := by
  haveI : Nontrivial (Formalism.L2.heckeAlg T.P.H.cover.B j w) := inferInstance
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (Formalism.L2.heckeAlg T.P.H.cover.B j w)
  obtain ⟨i, hi, -⟩ := T.P.H.cover.mx_all j w h1 h2 hw I hI
  exact ⟨i, (D.nd.locs_mem _ _ _).1 hi⟩
end GlobalTheory.NRows.Model
