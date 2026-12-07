-- Prove2me | solution 1 for GlobalTheory.FormInner.cj_relIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:49:41.574914+00:00
-- url     : https://prove2.me/submissions/560a1375-939e-4214-9376-3e279a366d5a

import Mathlib
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameEquivApply
import Definitions.hex_9f.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteStabMono
import Definitions.hex_9f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DoubleCosetMassEqRelIndexMulMass
import Definitions.hex_f2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinsetDoubleCosetsConjMaxCompact
import Definitions.hex_6f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantHermitianWeightForm
import Definitions.hex_51.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemStdLatticeIffIntegralCoords
import Definitions.hex_12.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_AddCharThetaLawRearrangementIdentity
import Definitions.hex_eb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteStabFrame
import Theorems.hex_1a.hex_de.Thm_GlobalTheory_FormInner_bounded_of_le
import Theorems.hex_b6.hex_b5.Thm_GlobalTheory_FormInner_congSub_relIndex
import Theorems.hex_9d.hex_df.Thm_GlobalTheory_FormInner_relIndex_of_le
import Theorems.hex_bd.hex_5a.Thm_P2M_GlobalTheory_FormInner_relIndex_of_le__31ac202e489b
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_c2.hex_b4.Thm_GlobalTheory_CongIndex_finite_index_conj
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
  Formalism.AUTREP NumberField IsDedekindDomain GlobalTheory.CoefDuty GlobalTheory.TwoLattices GlobalTheory.ClassRefine GlobalTheory.ClassPet
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FormInner
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
namespace GlobalTheory.FormInner
theorem _root_.solution {K : Subgroup (GAf L n)} (hle : K ≤ ReciprocityTheory.Aut.Umax L n) (hne : K.relIndex (ReciprocityTheory.Aut.Umax L n) ≠ 0) (x) :
    (TwoLattices.cj K x).relIndex K ≠ 0 := by
  obtain ⟨N, hN, h⟩ := (GlobalTheory.CongIndex.finite_index_conj L n _ (bounded_of_le le_rfl) x 1 one_pos).1
  have h1 : (TwoLattices.cj (ReciprocityTheory.Aut.Umax L n) x).relIndex (ReciprocityTheory.Aut.Umax L n) ≠ 0 :=
    relIndex_of_le (fun κ hκ => mem_cj.2 (h κ hκ).1) (congSub_relIndex (bounded_of_le le_rfl) hN)
  have h2 : (TwoLattices.cj K x).relIndex (TwoLattices.cj (ReciprocityTheory.Aut.Umax L n) x) ≠ 0 := by
    rw [TwoLattices.cj, TwoLattices.cj, Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective (MulAut.conj x⁻¹).surjective]
    exact hne
  exact relIndex_of_le' hle (Subgroup.relIndex_ne_zero_trans h2 h1)
end GlobalTheory.FormInner
