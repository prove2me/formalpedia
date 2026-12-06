-- Prove2me | solution 1 for GlobalTheory.SchrGrowth.phase_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:11:10.290481+00:00
-- url     : https://prove2.me/submissions/4d4ab039-6fe0-4d62-b195-a7e089da9255

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_f0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerTranslationSeminormBound
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_c3.hex_de.Thm_GlobalTheory_RatRow_phase


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SchrGrowth
open GlobalTheory.ArchUniq
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V]
namespace GlobalTheory.SchrGrowth
theorem _root_.solution {P : V → V → ℝ} (h : IsPairing P) (b y : V) :
    phase h b y = -(2 * Real.pi * Complex.I) * ((P y b : ℝ) : ℂ) := rfl
end GlobalTheory.SchrGrowth
