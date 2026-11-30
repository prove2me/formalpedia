-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisGal.isOpen_chamberPairOneTwo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T12:58:55.43081+00:00
-- url     : https://prove2.me/submissions/c1b82f47-9f20-4bc9-8403-84b72a76427b

import Mathlib
import Definitions.hex_89.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_StripEntire
import Definitions.hex_6b.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAffLine
import Definitions.hex_eb.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChamberPairThreeFour
import Theorems.hex_de.hex_4d.Thm_GlobalTheory_CompanionTheory_RgEisGal_open_convex2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology PositivityTheory.RgEis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisGal
namespace GlobalTheory.CompanionTheory.RgEisGal
theorem _root_.solution (M : ℝ) : IsOpen (chamberPairOneTwo M) :=
  (open_convex2 (-1) 0 0 1 1 0 M fun x => by
    simp only [chamberPairOneTwo, affR, Set.mem_setOf_eq]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith).1
end GlobalTheory.CompanionTheory.RgEisGal
