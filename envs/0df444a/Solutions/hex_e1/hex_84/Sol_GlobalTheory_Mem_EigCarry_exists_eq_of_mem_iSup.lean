-- Prove2me | solution 1 for GlobalTheory.Mem.EigCarry.exists_eq_of_mem_iSup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:49:07.755722+00:00
-- url     : https://prove2.me/submissions/15429300-ec9b-40b0-864b-9d151fd1ecbd

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_53.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasEigEigOfType
import Definitions.hex_66.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowTypePartLeEigensystemPartStatement
import Definitions.hex_ff.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurConstantsExistOnChainOfCuspRapidDecay
import Definitions.hex_8c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreClausesOfWeakCharacterisation
import Definitions.hex_f0.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JointEigenMemISup
import Definitions.hex_63.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqOfMemISup
import Theorems.hex_87.hex_b3.Thm_GlobalTheory_JointEigenSupremum_target
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_38.hex_c7.Thm_GlobalTheory_PowEntryCommutator_target


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.EigCarry
namespace GlobalTheory.Mem.EigCarry
theorem _root_.solution {ι κ M : Type} [AddCommGroup M] [Module ℂ M] (op : ι → Module.End ℂ M) (χ : κ → ι → ℂ)
    (E : κ → Submodule ℂ M) (hE : ∀ k, ∀ y ∈ E k, ∀ i, op i y = χ k i • y) (ψ : ι → ℂ) (x : M) (hx0 : x ≠ 0)
    (hx : ∀ i, op i x = ψ i • x) (hmem : x ∈ ⨆ k, E k) : ∃ k, χ k = ψ := by
  first
  | (rename_i h_3 h_4; revert ι κ M h_3 h_4 op χ E hE ψ x hx0 hx hmem; exact @_root_.GlobalTheory.JointEigenSupremum.target)
  | exact @_root_.GlobalTheory.JointEigenSupremum.target
  | exact _root_.GlobalTheory.JointEigenSupremum.target
  | (apply _root_.GlobalTheory.JointEigenSupremum.target <;> assumption)
  | (intros; apply _root_.GlobalTheory.JointEigenSupremum.target <;> assumption)
  | (intros; apply @_root_.GlobalTheory.JointEigenSupremum.target <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.JointEigenSupremum.target ..)
end GlobalTheory.Mem.EigCarry
