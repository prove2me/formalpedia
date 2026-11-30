-- Prove2me | solution 1 for GlobalTheory.AnArc.term_add_P0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T12:29:55.470727+00:00
-- url     : https://prove2.me/submissions/7a5f7047-feb1-4707-9422-a5b4ba0d9df5

import Mathlib
import Definitions.hex_7c.hex_17.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_DegeneratingToriPeriodMapEqBaseOfYEqZero
import Definitions.hex_5d.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CoeffFSumDerivEqFderiv
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Theorems.hex_6f.hex_9e.Thm_GlobalTheory_AnArc_Pw_zero
import Theorems.hex_db.hex_e9.Thm_GlobalTheory_AnArc_perFactor_of_y_eq_zero
import Theorems.hex_f7.hex_b5.Thm_GlobalTheory_AnArc_term_add_period


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm eTwoPi)
open GlobalTheory.AnArc
variable {O : Type} [CommRing O] [StarRing O] (A : AnArc O)
namespace GlobalTheory.AnArc
theorem _root_.solution {j : ℕ} {α : A.X} {th : (Fin A.gB → ℂ) → ℂ} (h : th ∈ A.Theta j α) {la : A.La}
    (hy : la.y = 0) (μ : A.X) (v : A.V) :
    A.term j α th μ (v + A.P0 la) = A.ah la.l v.2 ^ j * A.term j α th μ v := by
  have := A.term_add_period h 0 la μ v
  simpa [Pw_zero, hy, A.perFactor_of_y_eq_zero 0 hy] using this
end GlobalTheory.AnArc
