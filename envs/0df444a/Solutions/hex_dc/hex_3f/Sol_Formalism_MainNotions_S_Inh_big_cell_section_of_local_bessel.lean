-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.big_cell_section_of_local_bessel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:51:37.089903+00:00
-- url     : https://prove2.me/submissions/b0ced375-7c04-4c67-a7ce-37e0b128b507

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_22.hex_07.Thm_Formalism_MainNotions_S_Inh_big_cell_section_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution {k0 r : ℕ} (L : LocBessel (k0 + 1) r) : ∃ μsec, IsSection (k0 + 1) r L.z L.z' μsec :=
  big_cell_section_exists k0 r L.z L.z' L.hz.2 L.hz'.2 (L.hπ.imp fun _ hg => hg.1) (L.hπ'.imp fun _ hg => hg.1)
end Formalism.MainNotions.S.Inh
