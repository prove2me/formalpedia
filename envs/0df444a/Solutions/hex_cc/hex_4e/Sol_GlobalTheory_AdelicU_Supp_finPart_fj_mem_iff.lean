-- Prove2me | solution 1 for GlobalTheory.AdelicU.Supp.finPart_fj_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:02:38.810606+00:00
-- url     : https://prove2.me/submissions/a4972b3c-85aa-4451-9e4c-8d240771a545

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.Supp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
variable {σ}
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult GlobalTheory.IdemModTwo
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D) {v : HeightOneSpectrum (𝓞 D.host.F)}
namespace GlobalTheory.AdelicU.Supp
theorem _root_.solution (y : Fv D.host.F v) :
    finPart D (fj D (singleV D.host.F v y)) ∈ intAE D ↔ Valued.v y ≤ 1 := by
  refine ⟨fun h => ?_, fun h => AddSubgroup.subset_closure
    ⟨singleV D.host.F v y, fun u => by
      by_cases e : u = v
      · subst e; exact (evalV_singleFin_self u y).symm ▸ h
      · exact (evalV_singleFin_ne e y).symm ▸ zero_mem _, 1, rfl⟩⟩
  have key : ∀ z ∈ intAE D, Algebra.TensorProduct.map (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV D.host.F v)
      (AlgHom.id D.host.F D.host.E) z ∈ intLoc D.host.F D.host.E v := fun z hz => by
    induction hz using AddSubgroup.closure_induction with
    | mem z hz => obtain ⟨a, ha, x, rfl⟩ := hz; exact tmul_mem_intLoc (ha v) x
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ h h' => rw [map_add]; exact add_mem h h'
    | neg _ _ h => rw [map_neg]; exact neg_mem h
  have h2 := absFin_le_one_of_mem_intLoc (key _ h)
  change absFin _ v (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV D.host.F v (singleFin v y) ⊗ₜ (1 : D.host.E)) ≤ 1 at h2
  rw [evalV_singleFin_self, absFin_tmul_one] at h2
  exact Valued.toNormedField.norm_le_one_iff.1 (by exact_mod_cast h2)
end GlobalTheory.AdelicU.Supp
