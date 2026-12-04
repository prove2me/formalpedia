-- Prove2me | solution 1 for GlobalTheory.NL.LatFil.conv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:08:14.402849+00:00
-- url     : https://prove2.me/submissions/77942aff-771a-4a76-ac0d-88e163a9f36f

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_85.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltrationStatement
import Definitions.hex_6a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachImageDeRhamPlusComponentLevelStatement
import Definitions.hex_81.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionsSpanFullLatticeStatement
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation
import Definitions.hex_bf.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibilityStatement
import Definitions.hex_2f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeGradedOfLevelLe
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqFiltrationSumAtLevel
import Theorems.hex_d9.hex_0a.Thm_Bridge_TateSpanAlt_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.LatFil
variable {LL M R K : Type} [Field LL] [AddCommGroup M] [Module LL M] [CommRing R] [Ring K] [Module K R]
namespace GlobalTheory.NL.LatFil
theorem _root_.solution (D : Submodule LL M) (e : PowerSeries LL) (f : ℤ → M) (hf : ∀ r, f r ∈ D) (k : ℤ) :
    conv e f k ∈ D := by
  unfold conv
  exact finsum_induction (fun x => x ∈ D) D.zero_mem (fun _ _ => D.add_mem) fun j => D.smul_mem _ (hf _)
end GlobalTheory.NL.LatFil
