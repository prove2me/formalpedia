-- Prove2me | Theorems.hex_3d.hex_5a.Thm_P2M_PositivityTheory_RgUd_Form_U_Lift2_AvA_av_eigen__967cfb1efab1
-- name    : P2M_PositivityTheory_RgUd_Form_U_Lift2_AvA_av_eigen__967cfb1efab1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:26:21.927129+00:00
-- url     : https://prove2.me/theorems/3d5aaa3d-38b5-5f7f-8b96-7774dda730b0
-- title:
--   P2 M Positivity Theory Rg Ud Form U Lift2 Av A av eigen  967cfb1efab1: P2 M Positivity Theory Rg Ud Form U Lift2 Av A av eigen  967cfb1efab1
-- statement:
--   The P2 M Positivity Theory Rg Ud Form U Lift2 Av A av eigen  967cfb1efab1 construction uses the P2 M Positivity Theory Rg Ud Form U Lift2 Av A av eigen  967cfb1efab1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/LatticeIndexLifts/SummandInv.lean#L91-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/LatticeIndexLifts/SummandInv.lean#L91-L136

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
open Classical

theorem P2M_PositivityTheory_RgUd_Form_U_Lift2_AvA_av_eigen__967cfb1efab1 (φ : AddChar k Circle) (hφ : Continuous φ) (col : (Fin n → k) → V →ₗ[ℂ] V)
    (hc0 : ∀ v, col 0 v = v) (hca : ∀ x y v, col (x + y) v = col x (col y v)) (hsm : ∀ v, IsOpen {x | col x v = v})
    (E : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (ψ : AddChar k Circle) (η : Fin n → k)
    (hE : ∀ x u w, E (col x u) w = ((ψ (η ⬝ᵥ x) : Circle) : ℂ) * E u w)
    (A : AddSubgroup (Fin n → k)) (hA : Lat A) (ξ : Fin n → k) (v w : V) :
    E (av φ col ξ A v) w = if ∀ a ∈ A, ψ (η ⬝ᵥ a) = φ (ξ ⬝ᵥ a) then E v w else 0 := by sorry

alias «PositivityTheory».«RgUd».«Form».«U».«Lift2».«AvA».«av_eigen'» := P2M_PositivityTheory_RgUd_Form_U_Lift2_AvA_av_eigen__967cfb1efab1
