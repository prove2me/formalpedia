-- Prove2me | Theorems.hex_12.hex_1f.Thm_P2M_PositivityTheory_RgUd_Form_U_Atom_avg_zero__61ee62917f7d
-- name    : P2M_PositivityTheory_RgUd_Form_U_Atom_avg_zero__61ee62917f7d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:51:59.94334+00:00
-- url     : https://prove2.me/theorems/121fb2bc-6ccc-5c5b-b81d-411cb95f5d5b
-- title:
--   P2 M Positivity Theory Rg Ud Form U Atom avg zero  61ee62917f7d: P2 M Positivity Theory Rg Ud Form U Atom avg zero  61ee62917f7d
-- statement:
--   The P2 M Positivity Theory Rg Ud Form U Atom avg zero  61ee62917f7d construction uses the P2 M Positivity Theory Rg Ud Form U Atom avg zero  61ee62917f7d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/IsotropicAtoms/InvSmulEqOfSmulEq.lean#L252-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/IsotropicAtoms/InvSmulEqOfSmulEq.lean#L252-L255

import Definitions.hex_64.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_FinSumFinEquivSymmDite
import Definitions.hex_6a.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_ChartRestriction
import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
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
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Atom
open PositivityTheory.RgUd.Form
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {m N : ℕ} (h : m + 2 ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V)
  (ψ : AddChar k Circle)

theorem P2M_PositivityTheory_RgUd_Form_U_Atom_avg_zero__61ee62917f7d (hψ : Continuous ψ) (hπ : IsSmooth π) (ξ : Fin (m + 1) → k) {A : AddSubgroup (Fin (m + 1) → k)}
    (hA : IsLat A) : avg ψ h π ξ A 0 = 0 := by sorry

alias «PositivityTheory».«RgUd».«Form».«U».«Atom».«avg_zero'» := P2M_PositivityTheory_RgUd_Form_U_Atom_avg_zero__61ee62917f7d
