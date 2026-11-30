-- Prove2me | solution 1 for GlobalTheory.eig_decomp_T_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:19:33.644674+00:00
-- url     : https://prove2.me/submissions/9b00ee71-f0dc-4529-9646-7d7510d78da3

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_7b.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepTraceEqMulAlgebraTraceDvrStatement
import Definitions.hex_d2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenspacesOfRingHomsIndependentStatement
import Definitions.hex_5d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumActionsRingHomsStatement
import Definitions.hex_de.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrRepEigenspacesSpanTopStatement
import Definitions.hex_11.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumTraceEqStatement
import Definitions.hex_87.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepTraceEqMulAlgebraTraceStatement
import Definitions.hex_49.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumEigenMultiplicity
import Theorems.hex_4c.hex_3f.Thm_GlobalTheory_T_dvr_rep_eigenspaces_span_top
import Theorems.hex_e7.hex_b8.Thm_GlobalTheory_T_eigenspaces_of_ring_homs_independent
import Theorems.hex_08.hex_b6.Thm_GlobalTheory_T_rep_trace_eq_mul_algebra_trace
import Theorems.hex_ed.hex_7b.Thm_GlobalTheory_T_rep_trace_eq_mul_algebra_trace_dvr
import Theorems.hex_49.hex_d1.Thm_GlobalTheory_T_sandwich_datum_actions_ring_homs
import Theorems.hex_d4.hex_5f.Thm_GlobalTheory_T_sandwich_datum_trace_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (GlobalTheory.Sandwich.root ε).untilt p → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ] (N h : ℕ), h = Module.finrank ℤ_[p] Λ * N → ∀ (D : Datum ε h Λ), (iSupIndep (fun σ : Λ →+* O => eig C (actT D) σ) ∧ (⨆ σ : Λ →+* O, eig C (actT D) σ) = ⊤ ∧ ∀ τ : Λ →+* O, Module.finrank C (eig C (actT D) τ) = N) ∧ (iSupIndep (fun σ : Λ →+* O => eig C (actH D) σ) ∧ (⨆ σ : Λ →+* O, eig C (actH D) σ) = ⊤ ∧ ∀ τ : Λ →+* O, Module.finrank C (eig C (actH D) τ) = N) := by
  intro p _ C _ _ _ v O _ _ _ _ hv ε hε Λ _ _ _ _ _ _ N h hh D
  obtain ⟨⟨ρT, hρT⟩, ⟨ρH, hρH⟩⟩ := GlobalTheory.T.sandwich_datum_actions_ring_homs p O ε Λ h D
  have hT : ∀ a, (ρT a).trace = (N : O) * padicToO p O (Algebra.trace ℤ_[p] Λ a) := by
    intro a
    rw [congrFun hρT a, (GlobalTheory.T.sandwich_datum_trace_eq p C v O hv ε hε Λ h D a).2, GlobalTheory.T.rep_trace_eq_mul_algebra_trace p Λ N h hh D.ρT a,
      map_mul, map_natCast]
  have hH : ∀ a, (ρH a).trace = (N : O) * padicToO p O (Algebra.trace ℤ_[p] Λ a) := by
    intro a
    rw [congrFun hρH a, (GlobalTheory.T.sandwich_datum_trace_eq p C v O hv ε hε Λ h D a).1,
      (GlobalTheory.T.sandwich_datum_trace_eq p C v O hv ε hε Λ h D a).2, GlobalTheory.T.rep_trace_eq_mul_algebra_trace p Λ N h hh D.ρT a,
      map_mul, map_natCast]
  rw [← hρT, ← hρH]
  exact ⟨⟨GlobalTheory.T.eigenspaces_of_ring_homs_independent C O Λ h ρT hv.hom_inj, GlobalTheory.T.dvr_rep_eigenspaces_span_top p C v O hv Λ h ρT,
      GlobalTheory.T.rep_trace_eq_mul_algebra_trace_dvr p C v O hv Λ N h ρT hT⟩,
    ⟨GlobalTheory.T.eigenspaces_of_ring_homs_independent C O Λ h ρH hv.hom_inj, GlobalTheory.T.dvr_rep_eigenspaces_span_top p C v O hv Λ h ρH,
      GlobalTheory.T.rep_trace_eq_mul_algebra_trace_dvr p C v O hv Λ N h ρH hH⟩⟩
end GlobalTheory
