-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.map_dpowR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:24:15.236427+00:00
-- url     : https://prove2.me/submissions/6a3ab9ad-4247-4ce5-bff6-3f7860627b72

import Definitions.hex_7d.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDualGen
import Definitions.hex_09.hex_bc.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQRowAct
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
import Definitions.hex_d7.hex_0e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_MapIntRatComplex
import Theorems.hex_47.hex_1f.Thm_Formalism_GradedWeylDivisibility_lclosedeq_lpMinor_map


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
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (n c : ℕ) :
    map φ (dpowR R n c) = dpowR S n c := by
  unfold dpowR
  rw [map_pow, lclosedeq_lpMinor_map]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
