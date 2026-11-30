-- Prove2me | Theorems.hex_2b.hex_bb.Thm_PositivityTheory_RgUd_Form_U_Atom_finSumFinEquiv_symm_dite
-- name    : PositivityTheory.RgUd.Form.U.Atom.finSumFinEquiv_symm_dite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:52:44.033478+00:00
-- url     : https://prove2.me/theorems/2bbb9bf9-d025-54be-93a4-e7cc4bb80428
-- title:
--   Atom: fin Sum Fin Equiv symm dite
-- statement:
--   The Atom construction uses the fin Sum Fin Equiv symm dite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/IsotropicAtoms/FinSumFinEquivSymmDite.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/IsotropicAtoms/FinSumFinEquivSymmDite.lean#L15-L19

import Definitions.hex_e3.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_DerKer
import Definitions.hex_64.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_FinSumFinEquivSymmDite
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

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

theorem PositivityTheory.RgUd.Form.U.Atom.finSumFinEquiv_symm_dite (n r : ℕ) (x : Fin (n + r)) :
    finSumFinEquiv.symm x = if h : (x : ℕ) < n then Sum.inl ⟨x, h⟩ else Sum.inr ⟨x - n, by omega⟩ := by sorry
