-- Prove2me | solution 1 for P2M_GlobalTheory_IndefiniteRowSideFullHecke_MassFormulaPositivity_mass_formula__3da1bf28f740
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:40:31.200388+00:00
-- url     : https://prove2.me/submissions/7b840397-42db-4f5d-a792-8d8c3f78f21b

import Mathlib
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_df.hex_21.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MassBasic
import Definitions.hex_3e.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_MassFormulaPositivity
import Theorems.hex_2e.hex_b5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_MassFormulaPositivity_trace_pos
import Theorems.hex_fe.hex_c7.Thm_Formalism_HermitianLatticesTheory_massBasic
import Theorems.hex_b2.hex_ee.Thm_Formalism_ThetaLiftIndependence_classRepsDefinite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.MassFormulaPositivity
open NumberField Formalism.BasicNotions
namespace GlobalTheory.IndefiniteRowSideFullHecke.MassFormulaPositivity
theorem _root_.solution (D : D7) : letI := D.host.cmStar
    ∀ W : HSpace D.host.E, W.SigOK → (∀ τ : D.host.E →+* ℂ, W.sig τ = (2, 0)) →
      (∃ s, Formalism.ThetaLiftIndependence.IsClassReps W.hT W.L0 s) ∧
      (∀ L ∈ Formalism.HermitianLatticesTheory.genus W.hT W.L0, 0 < Nat.card (Formalism.ThetaLiftIndependence.autL W.hT L)) ∧
      (∀ s, Formalism.ThetaLiftIndependence.IsClassReps W.hT W.L0 s →
        Formalism.HermitianLatticesTheory.mass W.hT W.L0 = ∑ L ∈ s, ((Nat.card (Formalism.ThetaLiftIndependence.autL W.hT L) : ℕ) : ℝ)⁻¹) ∧
      0 < Formalism.HermitianLatticesTheory.mass W.hT W.L0 := by
  letI := D.host.cmStar
  intro W hs hp
  have hpos := trace_pos D.sp.cm.cmUnram.2.1 W hs hp
  obtain ⟨h1, h2, h3⟩ := Formalism.HermitianLatticesTheory.massBasic _ _ W.hT W.herm hpos W.L0 W.standardTuple_isLattice
  obtain ⟨-, hwt, -⟩ := Formalism.ThetaLiftIndependence.classRepsDefinite _ _ W.hT W.herm hpos W.L0 W.standardTuple_isLattice
  refine ⟨h1, fun L hL => ?_, h2, h3⟩
  obtain ⟨n, hn, hLn⟩ := hwt L hL
  have hc : Nat.card (Formalism.ThetaLiftIndependence.autL W.hT L) = n := by
    unfold Formalism.ThetaLiftIndependence.latWt at hLn
    exact_mod_cast inv_inj.mp hLn
  rw [hc]
  exact hn
end GlobalTheory.IndefiniteRowSideFullHecke.MassFormulaPositivity
