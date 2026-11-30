-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Atom.avgF_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:51:57.802991+00:00
-- url     : https://prove2.me/submissions/d367ade3-822c-4588-b327-29c16ab09a10

import Definitions.hex_64.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_FinSumFinEquivSymmDite
import Definitions.hex_6a.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_ChartRestriction
import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Theorems.hex_e8.hex_65.Thm_PositivityTheory_RgUd_Form_U_Atom_colEl_add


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
namespace PositivityTheory.RgUd.Form.U.Atom
theorem _root_.solution {ξ : Fin (m + 1) → k} {v : V} (a b : Fin (m + 1) → k) (hb : π (colEl k m N h b) v = v)
    (hb' : ψ (ξ ⬝ᵥ b) = 1) :
    (starRingEnd ℂ ((ψ (ξ ⬝ᵥ (a + b)) : Circle) : ℂ)) • π (colEl k m N h (a + b)) v =
      (starRingEnd ℂ ((ψ (ξ ⬝ᵥ a) : Circle) : ℂ)) • π (colEl k m N h a) v := by
  rw [dotProduct_add, AddChar.map_add_eq_mul, hb', mul_one, colEl_add, map_mul, Module.End.mul_apply, hb]
end PositivityTheory.RgUd.Form.U.Atom
