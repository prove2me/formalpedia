-- Prove2me | solution 1 for GlobalTheory.ColNorms.IndPres.sm_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:38:55.122446+00:00
-- url     : https://prove2.me/submissions/0f602565-e4ea-49f8-85bd-c3a869bd0531

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_d1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexOfLeNsmul
import Definitions.hex_c5.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPoints
import Definitions.hex_f2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeTransportPreservesSelfDual
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_8a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetIndicatorThetaTorsionTranslates
import Theorems.hex_e1.hex_85.Thm_GlobalTheory_ColNorms_IndPres_cj_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.IndPres
open Formalism.L2.Th1.H
namespace GlobalTheory.ColNorms.IndPres
theorem _root_.solution (x : ℂ) : Sm x ↔ ∃ y : TaylorLogMetric.Qbar, (y : ℂ) = x ∧ ∀ ρ : TaylorLogMetric.Qbar →ₐ[ℚ] ℂ, ‖ρ y‖ ≤ 1 := by
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨⟨x, h⟩, rfl, fun ρ => by rw [← cj_coe]; exact h' ρ⟩
  · rintro ⟨y, rfl, h⟩
    exact ⟨y.2, fun ρ => by rw [cj_coe ρ _ y.2]; exact h ρ⟩
end GlobalTheory.ColNorms.IndPres
