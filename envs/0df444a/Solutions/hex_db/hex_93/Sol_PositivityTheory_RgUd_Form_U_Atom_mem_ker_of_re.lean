-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Atom.mem_ker_of_re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:07:26.440681+00:00
-- url     : https://prove2.me/submissions/d7070bc1-137e-4afc-b1ba-c6f8f3be6d33

import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Definitions.hex_9d.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_EventuallyMemLat
import Theorems.hex_5e.hex_cd.Thm_GlobalTheory_CompanionTheory_Herm_apply_eq_zero_of_isotropic
import Theorems.hex_1f.hex_7b.Thm_PositivityTheory_RgUd_Form_U_Atom_apply_eq_zero_of_isotropic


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
variable {ψ : AddChar k Circle} {m N : ℕ} {h : m + 2 ≤ N} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin N) k) V} {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
local notation "LT" => {A : AddSubgroup (Fin (m + 1) → k) // IsLat A}
variable (hψ : Continuous ψ) (hπ : IsSmooth π) (hpsd : IsPsd B) (hB : MirEq π (m + 1) h s B)
include hψ hπ hpsd hB
namespace PositivityTheory.RgUd.Form.U.Atom
theorem _root_.solution (x : V) (hx : (B x x).re = 0) : x ∈ LinearMap.ker B := by
  rw [LinearMap.mem_ker]
  ext w
  exact apply_eq_zero_of_isotropic B hpsd.1 hpsd.2 x hx w
end PositivityTheory.RgUd.Form.U.Atom
