-- Prove2me | Theorems.hex_0e.hex_a3.Thm_P2M_PositivityTheory_RgUd_Form_U_Lift2_AvA_av_eq__750b7f077d7d
-- name    : P2M_PositivityTheory_RgUd_Form_U_Lift2_AvA_av_eq__750b7f077d7d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:04:39.762261+00:00
-- url     : https://prove2.me/theorems/0ea30972-d4d0-53fa-a711-bec5bc04e3b3
-- title:
--   P2 M Positivity Theory Rg Ud Form U Lift2 Av A av eq  750b7f077d7d: P2 M Positivity Theory Rg Ud Form U Lift2 Av A av eq  750b7f077d7d
-- statement:
--   The P2 M Positivity Theory Rg Ud Form U Lift2 Av A av eq  750b7f077d7d construction uses the P2 M Positivity Theory Rg Ud Form U Lift2 Av A av eq  750b7f077d7d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/LatticeIndexLifts/SummandInv.lean#L72-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/LatticeIndexLifts/SummandInv.lean#L72-L83

import Definitions.hex_b8.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_SumCharEqZero
import Definitions.hex_f9.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_SummandInv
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
open scoped Topology
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Lift2 PositivityTheory.RgUd.Form.U.Lift2.AvA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}

theorem P2M_PositivityTheory_RgUd_Form_U_Lift2_AvA_av_eq__750b7f077d7d (φ : AddChar k Circle) (col : (Fin n → k) → V →ₗ[ℂ] V)
    (hca : ∀ x y v, col (x + y) v = col x (col y v))
    (A : AddSubgroup (Fin n → k)) (ξ : Fin n → k) (v : V) (p : AddSubgroup (Fin n → k) × Finset (Fin n → k))
    (hp : AD φ col ξ A v p) :
    av φ col ξ A v = ((p.2.card : ℂ)⁻¹) • ∑ t ∈ p.2, (starRingEnd ℂ ((φ (ξ ⬝ᵥ t) : Circle) : ℂ)) • col t v := by sorry

alias «PositivityTheory».«RgUd».«Form».«U».«Lift2».«AvA».«av_eq'» := P2M_PositivityTheory_RgUd_Form_U_Lift2_AvA_av_eq__750b7f077d7d
