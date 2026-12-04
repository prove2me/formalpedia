-- Prove2me | solution 1 for Formalism.L2.Ker.rf_int_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:29:34.731248+00:00
-- url     : https://prove2.me/submissions/90b4cf4d-267c-4a97-ba0c-62437512dfb3

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_d0.hex_0e.Thm_Formalism_L2_Ker_rf_altE_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.Ker
theorem _root_.solution (H : Sesq V) (hH : IsHerm H) {x y : V} (h : ∃ m : ℤ, altE H x y = (m : ℝ)) : ∃ m : ℤ, altE H y x = (m : ℝ) := by
  obtain ⟨m, hm⟩ := h
  exact ⟨-m, by rw [rf_altE_swap H hH x y, hm, Int.cast_neg]⟩
end Formalism.L2.Ker
