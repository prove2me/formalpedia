-- Prove2me | Theorems.hex_33.hex_3e.Thm_PositivityTheory_ThKF0_Chr_Ax_box_ne
-- name    : PositivityTheory.ThKF0.Chr.Ax.box_ne
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T05:53:08.630342+00:00
-- url     : https://prove2.me/theorems/333eae16-dcae-4310-8b9a-9d0048b9d39b
-- title:
--   Ax: box ne
-- statement:
--   The Ax construction uses the box ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/BoxCancel.lean#L169-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/BoxCancel.lean#L169-L176

import Definitions.hex_0e.hex_41.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_SchrodingerApplyZeroOfFst
import Definitions.hex_e2.hex_52.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_BoxCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Chr
open Matrix GlobalTheory.WeilM
variable {R : Type} [CommRing R] {κ κ₁ : Type}
variable [Fintype κ] [Fintype κ₁]
variable [Invertible (2 : R)] {C : TestClass R} {ψ : AddChar R ℂ}
variable {S : V R κ ≃ₗ[R] V R κ} {j : κ₁ → κ} {e : ((κ → R) → ℂ) →ₗ[ℂ] ((κ₁ → R) → ℂ)}
  {E : ((κ ⊕ κ → R) → ℂ) →ₗ[ℂ] ((κ₁ ⊕ κ₁ → R) → ℂ)}

theorem PositivityTheory.ThKF0.Chr.Ax.box_ne (h : Ax C ψ) (hS : IsSp S) (hj : Function.Injective j) (hE : IsE C ψ (dbS S) (Sum.map j j) E)
    {l : ((κ₁ ⊕ κ₁ → R) → ℂ) →ₗ[ℂ] ℂ} (hl : Cyc C ψ l) : ∃ φ₁ ∈ C.sp κ, ∃ φ₂ ∈ C.sp κ, l (E (boxFun φ₁ φ₂)) ≠ 0 := by sorry
