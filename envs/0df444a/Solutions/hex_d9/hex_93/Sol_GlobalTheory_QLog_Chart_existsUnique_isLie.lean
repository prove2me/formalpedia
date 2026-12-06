-- Prove2me | solution 1 for GlobalTheory.QLog.Chart.existsUnique_isLie
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:23:52.95284+00:00
-- url     : https://prove2.me/submissions/7e4f87e3-e336-4bd9-8a2e-b1492e0bfcf0

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_01.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEvDefectDvd
import Definitions.hex_12.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefectCompat
import Definitions.hex_35.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLieOfAdditive
import Definitions.hex_b3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsLie
import Theorems.hex_d4.hex_3e.Thm_GlobalTheory_LieOfAdditive_existsUnique_lie_of_additive
import Theorems.hex_66.hex_65.Thm_GlobalTheory_QLog_In_top_iff
import Theorems.hex_fa.hex_dc.Thm_GlobalTheory_QLog_cobOne_ev_defect_dvd
import Theorems.hex_49.hex_ed.Thm_GlobalTheory_QLog_defect_compat
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory
theorem solution : ∀ (p : ℕ) [Fact p.Prime] (O E : Type) [CommRing O] [CommRing E] [Algebra O E], IsFrame p E (RingHom.id O) → ∀ (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d), ∀ (f : MvPowerSeries (Fin d) E), QL c.μ ⊤ f → ∃! l : G.dual.Lie, c.IsLie f l := by
  intro p _ O E _ _ _ hF G d c f hf
  haveI : IsAdicComplete (Ideal.span {(p : O)}) O := hF.complete
  have hinj : Function.Injective (MvPowerSeries.map (σ := Fin d) (algebraMap O E)) := by
    intro s t h
    ext α
    have := congrArg (MvPowerSeries.coeff α) h
    simp only [MvPowerSeries.coeff_map] at this
    exact hF.inj this
  obtain ⟨hex, hcomp⟩ := GlobalTheory.QLog.defect_compat p O E hF G d c f hf
  choose s hs _ using fun n : ℕ => hex (p ^ n)
  have hadd := GlobalTheory.QLog.cobOne_ev_defect_dvd p O E hF G d c f hf
  obtain ⟨l, hl, huniq⟩ := GlobalTheory.LieOfAdditive.existsUnique_lie_of_additive p O G (fun n => c.ev n (s n))
    (fun n => hadd n (s n) (hs n)) (fun n => hcomp n (s n) (s (n + 1)) (hs n) (hs (n + 1)))
  refine ⟨l, ⟨fun n => In.top_iff.2 ⟨s n, hs n⟩, ?_⟩, ?_⟩
  · intro n w φ t hφ ht
    have : t = s n := hinj (ht.trans (hs n).symm)
    subst this
    exact hl n w φ hφ
  · intro l' hl'
    exact huniq l' fun n w φ hφ => hl'.2 n w φ (s n) hφ (hs n)
