-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Atom.avg_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:33:28.868041+00:00
-- url     : https://prove2.me/submissions/84ca9180-1453-4697-a0c9-421c9a59dd18

import Definitions.hex_64.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_FinSumFinEquivSymmDite
import Definitions.hex_6a.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_ChartRestriction
import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Theorems.hex_c5.hex_95.Thm_PositivityTheory_RgUd_Form_U_Atom_isOpen_stabSub
import Theorems.hex_01.hex_02.Thm_PositivityTheory_RgUd_Form_U_Atom_avg_eq
import Theorems.hex_e9.hex_92.Thm_PositivityTheory_RgUd_Form_U_Atom_exists_avgData
import Theorems.hex_48.hex_5f.Thm_PositivityTheory_RgUd_Form_U_Atom_avgData_of_fix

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
theorem _root_.solution (hψ : Continuous ψ) (hπ : IsSmooth π) (ξ : Fin (m + 1) → k) {A : AddSubgroup (Fin (m + 1) → k)}
    (hA : IsLat A) (c : ℂ) (v : V) : avg ψ h π ξ A (c • v) = c • avg ψ h π ξ A v := by
  obtain ⟨p, hp, -⟩ := exists_avgData h π ψ hψ hπ ξ hA v (stabSub h π v) (isOpen_stabSub h π hπ v)
  have hpc : AvgData ψ h π ξ A (c • v) p :=
    avgData_of_fix h π ψ hp (fun a ha => by rw [map_smul, hp.2.2.1 a ha])
  rw [avg_eq h π ψ hpc, avg_eq h π ψ hp, smul_comm c]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, smul_comm]
end PositivityTheory.RgUd.Form.U.Atom
