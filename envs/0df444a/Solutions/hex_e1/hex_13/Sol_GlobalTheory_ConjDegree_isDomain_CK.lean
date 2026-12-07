-- Prove2me | solution 1 for GlobalTheory.ConjDegree.isDomain_CK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:06:28.762823+00:00
-- url     : https://prove2.me/submissions/cfc15c13-e773-4396-b789-5550fd9a6a3c

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjCongr
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_87.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDvdNorm
import Definitions.hex_75.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePeriodMemFiltrationZero
import Definitions.hex_9b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDegreeOfNotMemFilTwo
import Definitions.hex_ab.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodRingEmbeddingProperties
import Definitions.hex_ca.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LtSeriesCoeffEqZero
import Definitions.hex_2e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EvaluationPowerSeriesShift
import Definitions.hex_a5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodRingNoZeroDivisors
import Definitions.hex_12.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodTensorMapInjective
import Definitions.hex_fe.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiedTensorInj
import Definitions.hex_f1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEqZeroOfStable
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
import Definitions.hex_0f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEigenFilOneIsUnitExactDegree
import Definitions.hex_29.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlus
import Definitions.hex_6b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalPeriodRingsDataUnramifiedLaws
import Definitions.hex_1d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodConjugateNotMemFiltrationOne
import Theorems.hex_ec.hex_ca.Thm_GlobalTheory_ConjDegree_jB_injective
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_3b.hex_22.Thm_GlobalTheory_ConjPeriod_conj_inC
import Theorems.hex_bc.hex_e2.Thm_GlobalTheory_ConjPeriod_conj_inK
import Theorems.hex_c4.hex_a3.Thm_GlobalTheory_CrisInj_exists_coord
import Theorems.hex_56.hex_96.Thm_GlobalTheory_CrisInj_exists_frac
import Theorems.hex_f3.hex_35.Thm_GlobalTheory_CrisInj_li_of_frac
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_91.hex_80.Thm_GlobalTheory_LocTensor_tied_tensor_inj
import Theorems.hex_56.hex_59.Thm_GlobalTheory_RegularRing_isField_of_tied
import Theorems.hex_b1.hex_73.Thm_GlobalTheory_UnramDisjoint_linearIndependent_Kur
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.BKReal GlobalTheory.ConjPeriod
open GlobalTheory.MemLoc GlobalTheory.ConjNorm Formalism.BasicNotions.Examples₂.LB GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.ConjDegree
variable {l : ℕ} [hl : Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
variable (T : LocTied l P AI) (K : FinExt l)
include T
namespace GlobalTheory.ConjDegree
theorem _root_.solution : IsDomain (CK K) := by
  haveI : IsDomain P.R.BdR := (GlobalTheory.RegularRing.isField_of_tied T).isDomain
  refine Function.Injective.isDomain ((conj T K 0 K.1.val (compat_zero T K)).comp (toB K))
    ((injective_iff_map_eq_zero _).2 fun z hz => ?_)
  let b := Module.finBasis (W0 K) ↥(OL K)
  have hb := GlobalTheory.UnramDisjoint.linearIndependent_Kur l K _ _
    (GlobalTheory.CrisInj.li_of_frac (W := W0 K) (F := ↥(K0 K)) (oK K) (IsFractionRing.injective ↥(OL K) ↥K.1)
      (thetaW_injective K) (GlobalTheory.CrisInj.exists_frac K) _ b.linearIndependent)
  obtain ⟨a, ha⟩ := GlobalTheory.CrisInj.exists_coord (A := Per.Acris l) b z
  have ha' : z = ∑ i, inC K (a i) * inI K (b i) :=
    ha.trans (Finset.sum_congr (M := CK K) rfl fun i _ => GlobalTheory.AcrisK.tmul_eq K _ _)
  have h0 := GlobalTheory.LocTensor.tied_tensor_inj l P AI T _ _ hb (fun i => jB T (a i)) (by
    rw [← hz, ha', map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RingHom.comp_apply, map_mul, map_mul, ← inK_oK, conj_inC, conj_inK, mul_comm]
    rfl)
  rw [ha']
  exact Finset.sum_eq_zero fun i _ => by
    rw [jB_injective T ((h0 i).trans (map_zero _).symm), map_zero, zero_mul]
end GlobalTheory.ConjDegree
