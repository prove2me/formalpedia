-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.msCount_of_keys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:59:33.276425+00:00
-- url     : https://prove2.me/submissions/cc72d20d-9b5a-4d12-aaf2-89abb20afba8

import Definitions.hex_86.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsDual
import Definitions.hex_e7.hex_53.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsKey
import Theorems.hex_d3.hex_d0.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_isoCount_of_keys
import Theorems.hex_ad.hex_17.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_msCount_of_isoCount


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
theorem _root_.solution (D : D7) (C₀ : ℝ) (hC : 1 ≤ C₀)
    (h : ∀ u : D.what₂.Word,
      (∀ i ≤ D.R.m, KeyBound (D.sp.X i) (Tu D u ^ (2 * D.R.f)) (msLat D u C₀ (D.R.N i))) ∧
      KeyBound D.sp.X' 1 (msLat D u C₀ (D.R.N D.R.m - 1))) : MsCount D C₀ :=
  msCount_of_isoCount D C₀ hC (isoCount_of_keys D C₀ h)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
