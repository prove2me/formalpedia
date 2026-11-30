-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.phiIt_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:35:02.990128+00:00
-- url     : https://prove2.me/submissions/02852ba1-05aa-4f07-8cb3-4a0c5c77a1be

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_29.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_PhiItSmul
import Theorems.hex_c5.hex_d3.Thm_Formalism_MainNotions_WachCoordinates_Br_q_mem
import Theorems.hex_6a.hex_72.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br___mem_b3d7cbc63cdb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {O : Type} [CommRing O] {Bs : Formalism.ExponentWindows.E.Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
variable (L : Formalism.ExponentWindows.E.Lat Bs n V)
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution (hh : ℕ) (h5 : ∀ i, L.P5M i hh) (k : ℕ) :
    ∃ Pr ∈ PsM Bs, ∀ i, ∀ x ∈ L.N i, Pr • L.phiIt i k x ∈ L.N (i + (k : ZMod n)) := by
  induction k with
  | zero =>
    refine ⟨1, one_mem _, fun i x hx => ?_⟩
    rw [one_smul, Nat.cast_zero, add_zero]
    exact hx
  | succ k ih =>
    obtain ⟨Pr, hPr, h⟩ := ih
    refine ⟨Bs.q ^ hh * Bs.φ Pr, mul_mem (pow_mem q_mem _) (φ_mem hPr), fun i x hx => ?_⟩
    rw [Formalism.ExponentWindows.E.Lat.phiIt, mul_smul, ← L.φ_semi]
    apply h5
    have e : i + ((k + 1 : ℕ) : ZMod n) - 1 = i + (k : ZMod n) := by push_cast; ring
    rw [e]
    exact h i x hx
end Formalism.MainNotions.WachCoordinates.Br
