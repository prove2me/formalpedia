-- Prove2me | Theorems.hex_30.hex_42.Thm_PositivityTheory_RgUd_Form_U_Lift2_AvA_gram
-- name    : PositivityTheory.RgUd.Form.U.Lift2.AvA.gram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:21:30.114913+00:00
-- url     : https://prove2.me/theorems/30427461-8b4b-5aab-b2f4-bb031b0c77d5
-- title:
--   Av A: gram
-- statement:
--   The Av A construction uses the gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/LatticeIndexLifts/BesselAbs.lean#L19-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/LatticeIndexLifts/BesselAbs.lean#L19-L53

import Definitions.hex_f9.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_SummandInv
import Definitions.hex_59.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_BesselAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Lift2 PositivityTheory.RgUd.Form.U.Lift2.AvA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}

theorem PositivityTheory.RgUd.Form.U.Lift2.AvA.gram (φ : AddChar k Circle) (col : (Fin n → k) → V →ₗ[ℂ] V)
    (hc0 : ∀ v, col 0 v = v) (hca : ∀ x y v, col (x + y) v = col x (col y v))
    (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (hBc : ∀ x v w, B (col x v) (col x w) = B v w)
    (A H : AddSubgroup (Fin n → k)) (hHA : H ≤ A) (T : Finset (Fin n → k))
    (hT : ∀ t ∈ T, t ∈ A) (hu : ∀ a ∈ A, ∃! t, t ∈ T ∧ a - t ∈ H)
    (v : V) (hv : ∀ a ∈ H, col a v = v) (ξ ζ : Fin n → k) (hξ : ∀ a ∈ H, φ (ξ ⬝ᵥ a) = 1) :
    B (∑ t ∈ T, (starRingEnd ℂ ((φ (ξ ⬝ᵥ t) : Circle) : ℂ)) • col t v)
        (∑ r ∈ T, (starRingEnd ℂ ((φ (ζ ⬝ᵥ r) : Circle) : ℂ)) • col r v)
      = (∑ r ∈ T, ((((φ (ξ ⬝ᵥ r))⁻¹ * φ (ζ ⬝ᵥ r) : Circle)) : ℂ)) *
          ∑ t ∈ T, starRingEnd ℂ ((φ (ξ ⬝ᵥ t) : Circle) : ℂ) * B (col t v) v := by sorry
