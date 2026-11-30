-- Prove2me | solution 1 for PositivityTheory.HtPt.Re.stabadd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:54:45.529256+00:00
-- url     : https://prove2.me/submissions/3ecf5dfc-8269-4d8f-bbe7-efb5954e2b61

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_57.hex_6a.Def_ReciprocityTheory_DualLattices_MemDualLat
import Definitions.hex_e0.hex_c0.Def_ReciprocityTheory_DualLattices_IsUnitDetOfSpanEq
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_2c.hex_20.Def_ReciprocityTheory_DualLattices_MemOfSumSingleEqZero
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_c4.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReBase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Re
namespace PositivityTheory.HtPt.Re
theorem _root_.solution : ∀ (C : Type) [Field C] (R : Type) [CommRing R] [Algebra R C], ∀ (N : Type) [AddCommGroup N] [Fintype N] [DecidableEq N], ∀ (N' : Type) [AddCommGroup N'] [Fintype N'] [DecidableEq N'], ∀ (AA : HopfOrder (C := C) R N) (AA' : HopfOrder (C := C) R N') (e e' : N →+ N'), (∀ g ∈ AA'.carrier, (fun x => g (e x)) ∈ AA.carrier) → (∀ g ∈ AA'.carrier, (fun x => g (e' x)) ∈ AA.carrier) → (∀ g ∈ AA'.carrier, (fun x => g (e x + e' x)) ∈ AA.carrier) ∧ (∀ g ∈ AA'.carrier, (fun x => g (e x - e' x)) ∈ AA.carrier) := by
  intro C _ R _ _ N _ _ _ N' _ _ _ AA AA' e e' he he'
  have key : ∀ a b : N → N', (∀ g ∈ AA'.carrier, (fun x => g (a x)) ∈ AA.carrier) →
      (∀ g ∈ AA'.carrier, (fun x => g (b x)) ∈ AA.carrier) →
      ∀ g ∈ AA'.carrier, (fun x => g (a x + b x)) ∈ AA.carrier := by
    intro a b ha hb g hg
    have h : (tensorSpan R AA'.carrier).map
        (LinearMap.funLeft R C (fun x : N => (a x, b x))) ≤ AA.carrier := by
      rw [tensorSpan, Submodule.map_span_le]
      rintro F ⟨u, hu, w, hw, rfl⟩
      exact AA.mul_mem _ _ (ha u hu) (hb w hw)
    exact h (Submodule.mem_map_of_mem (AA'.comul g hg))
  refine ⟨key e e' he he', fun g hg => ?_⟩
  have := key e (fun x => - e' x) he (fun g hg => he' _ (AA'.antipode g hg)) g hg
  simpa only [sub_eq_add_neg] using this
end PositivityTheory.HtPt.Re
