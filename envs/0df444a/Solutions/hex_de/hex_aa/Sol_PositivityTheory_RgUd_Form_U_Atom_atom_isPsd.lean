-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Atom.atom_isPsd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:29:29.488475+00:00
-- url     : https://prove2.me/submissions/3b9469cd-7f4f-4d95-aeeb-d3528cd16d99

import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Definitions.hex_9d.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_EventuallyMemLat
import Theorems.hex_d1.hex_f5.Thm_PositivityTheory_RgUd_Form_U_Atom_atom_herm
import Theorems.hex_61.hex_5e.Thm_PositivityTheory_RgUd_Form_U_Atom_atom_nonneg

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
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir Filter Topology
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Atom
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {m N : ℕ} {h : m + 2 ≤ N} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin N) k) V} {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
local notation "P" => avg (1 : AddChar k Circle) h π 0
local notation "LT" => {A : AddSubgroup (Fin (m + 1) → k) // IsLat A}
variable (hπ : IsSmooth π) (hpsd : IsPsd B) (hB : MirEq π (m + 1) h s B)
include hπ hpsd hB
namespace PositivityTheory.RgUd.Form.U.Atom
theorem _root_.solution : IsPsd (atomForm hπ hpsd hB) :=
  ⟨atom_herm hπ hpsd hB, atom_nonneg hπ hpsd hB⟩
end PositivityTheory.RgUd.Form.U.Atom
