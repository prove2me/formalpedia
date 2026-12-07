-- Prove2me | solution 1 for GlobalTheory.LTTateC.map_lubinTateHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:51:27.898091+00:00
-- url     : https://prove2.me/submissions/4ebfc0f5-7596-422e-a83e-1c1268712d08

import Mathlib
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_cf.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateAction
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ExistsNotInduces
import Definitions.hex_f0.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsAdicCompleteOfLe
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_eb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfHasSumZero
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_62.hex_d7.Thm_GroundTheory_LocalField_FormalGroup_subst_lubinTateHom
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LTTateC
open GroundTheory.LocalField.FormalGroup
variable {A B : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Finite (IsLocalRing.ResidueField B)]
namespace GlobalTheory.LTTateC
theorem _root_.solution (e : A ≃+* B) {π : A} (hπ : Irreducible π) {f : PowerSeries A}
    (hf : IsLubinTateSeries π f) {π' : B} (hπ' : Irreducible π') {f' : PowerSeries B}
    (hf' : IsLubinTateSeries π' f') (hff : PowerSeries.map (e : A →+* B) f = f') (a : A) :
    PowerSeries.map (e : A →+* B) (lubinTateHom hπ hf hf a).toPowerSeries =
      (lubinTateHom hπ' hf' hf' (e a)).toPowerSeries := by
  refine eq_lubinTateHom_toPowerSeries hπ' hf' hf' _ ?_ ?_ ?_
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, (lubinTateHom hπ hf hf a).constantCoeff_eq_zero, map_zero]
  · rw [PowerSeries.coeff_map, coeff_one_lubinTateHom]; rfl
  · have h := congrArg (PowerSeries.map (e : A →+* B)) (subst_lubinTateHom hπ hf hf a)
    have h1 := PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero' (lubinTateHom hπ hf hf a).constantCoeff_eq_zero) (h := (e : A →+* B)) f
    have h2 := PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hf.constantCoeff_eq_zero) (h := (e : A →+* B)) (lubinTateHom hπ hf hf a).toPowerSeries
    subst hff
    exact h1.symm.trans (h.trans h2)
end GlobalTheory.LTTateC
