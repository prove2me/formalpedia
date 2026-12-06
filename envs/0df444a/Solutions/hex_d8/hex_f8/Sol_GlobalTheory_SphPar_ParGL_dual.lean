-- Prove2me | solution 1 for GlobalTheory.SphPar.ParGL.dual
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:14:50.906022+00:00
-- url     : https://prove2.me/submissions/60373c68-adcc-4b8b-a4be-d8ea7e72cddb

import Mathlib
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
import Definitions.hex_e8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMul
import Definitions.hex_1b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DenseFrobeniusSplitPlaces
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_f5.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LinearCoefficientData
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_83.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceOffLevelSetProperties
import Definitions.hex_95.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRepresentativesOfSupportStatement
import Definitions.hex_9f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorSupportTransferRankStatement
import Definitions.hex_85.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalCoefficientElementarySymmStatement
import Definitions.hex_99.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionDualLabelStatement
import Definitions.hex_33.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorDualLabelStatement
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyScaledInverse
import Definitions.hex_8c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedConjugatePlaceUniformiserStatement
import Definitions.hex_ce.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularWeightsOfGapTwo
import Definitions.hex_55.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitDetRowOfGaloisRow
import Theorems.hex_40.hex_58.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PolarisedDualSystem_dualLab_dualLab
import Theorems.hex_9e.hex_2e.Thm_GlobalTheory_T_spherical_function_dual_label
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta
open Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.L2.DIV Polynomial GlobalTheory.IndefiniteRowSideFullHecke.PolarisedDualSystem GlobalTheory.HeckeParts
open Formalism.IndefR.Bridge (SplitOff)
open scoped TensorProduct
open GlobalTheory GlobalTheory.SphPar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.UG
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {n : ℕ} {lab lab' : List ℤ → Prop}
  {c c' : List ℤ → ℂ} {s : Multiset ℂ}
theorem solution (h : ParGL P n lab (fun d => c (dualLab d)) s) (hl : ∀ d, lab' d → d.length = n ∧ lab (dualLab d)) :
    ParGL P n lab' c (s.map (·⁻¹)) := by
  have h0 : (0 : ℂ) ∉ s.map (·⁻¹) := fun e => by
    obtain ⟨a, ha, e⟩ := Multiset.mem_map.1 e
    exact h.2.1 (inv_eq_zero.1 e ▸ ha)
  refine ⟨by rw [Multiset.card_map, h.1], h0, fun α hα φ hφ d hd => ?_⟩
  obtain ⟨φ', h1, h2, h3⟩ := GlobalTheory.T.spherical_function_dual_label E P n α φ
    (fun i e => h0 (hα ▸ Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, e⟩)) hφ
  have e : Finset.univ.val.map (fun i : Fin n => (α i.rev)⁻¹) = s := by
    have e1 : Finset.univ.val.map (fun i : Fin n => (α i.rev)⁻¹) = (Finset.univ.val.map α).map (·⁻¹) := by
      conv_rhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm]
      simp only [Multiset.map_map, Function.comp_def, Fin.revPerm_apply]
    rw [e1, hα, Multiset.map_map]
    simp
  have := h.2.2 _ e φ' h1 _ (hl d hd).2
  beta_reduce at this
  rwa [h3 d (hl d hd).1, dualLab_dualLab, h2] at this
