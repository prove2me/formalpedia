-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.isoCount_of_keys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:17:35.434206+00:00
-- url     : https://prove2.me/submissions/a581fa4f-4e77-46a1-8a82-12fba4306b8f

import Definitions.hex_86.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsDual
import Definitions.hex_e7.hex_53.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsKey
import Theorems.hex_32.hex_28.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_iso_reps_of_keyBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (D : D7) (C₀ : ℝ)
    (h : ∀ u : D.what₂.Word,
      (∀ i ≤ D.R.m, KeyBound (D.sp.X i) (Tu D u ^ (2 * D.R.f)) (msLat D u C₀ (D.R.N i))) ∧
      KeyBound D.sp.X' 1 (msLat D u C₀ (D.R.N D.R.m - 1))) : IsoCount D C₀ := by
  intro u
  exact ⟨fun i hi ι _ L hL => iso_reps_of_keyBound _ _ _ ((h u).1 i hi) L hL,
    fun ι _ L hL => iso_reps_of_keyBound _ _ _ (h u).2 L hL⟩
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
