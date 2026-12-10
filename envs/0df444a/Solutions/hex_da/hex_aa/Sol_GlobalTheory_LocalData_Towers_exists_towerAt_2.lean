-- Prove2me | solution 2 for GlobalTheory.LocalData.Towers.exists_towerAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T08:13:42.739505+00:00
-- url     : https://prove2.me/submissions/ff83e11a-46bf-43ac-8a26-afa23ba990a4

import Mathlib
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_c6.hex_66.Def_Formalism_LocalToGlobal_ProjectiveLattices_LatPAddRight
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_da.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepLaws
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a0.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLocalModelSystemAmpleFramesFullLevelStatement
import Definitions.hex_64.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomExtensionSemiAbelianDiscreteValuationRingStatement
import Definitions.hex_75.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFullLevelAmpleModelOfSemistableReductionStatement
import Definitions.hex_d7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemistableReductionPpavPadicFieldStatement
import Definitions.hex_82.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliSchemeLevelMapsHeckePointsStatement
import Definitions.hex_b1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHoldStatement
import Definitions.hex_7e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTransitionMapRaisedModelsStatement
import Definitions.hex_d6.hex_29.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SemiAbelianHomExtendsUniquelyOverDvrStatement
import Definitions.hex_8b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TypeFnPeriodExistModuliNonemptyStatement
import Definitions.hex_2c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModuliConsequenceOfAbelianSchemeLawsStatement
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
import Definitions.hex_39.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrimeToPartLevelExistsUniqueMono
import Definitions.hex_cf.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsValuationSubringComapEqNonunits
import Definitions.hex_9b.hex_69.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_ExistsGoodLevel
import Definitions.hex_4c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsTower
import Theorems.hex_7c.hex_b5.Thm_GlobalTheory_LocalData_Towers_exists_valuationSubring
import Theorems.hex_ac.hex_ec.Thm_GlobalTheory_LocalData_Towers_baseAt_of_eq
import Theorems.hex_3d.hex_44.Thm_GlobalTheory_LocalData_Towers_exists_coeff_ge
import Theorems.hex_7e.hex_e6.Thm_GlobalTheory_LocalData_Towers_dvd_deeper
import Theorems.hex_f7.hex_db.Thm_GlobalTheory_LocalData_Towers_exists_transition
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f8.hex_7f.Thm_GlobalTheory_GlobalModelGuards_exists_prime_eq
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_db.hex_41.Thm_GlobalTheory_T_cmModuli_consequence_of_abelianSchemeLaws
import Theorems.hex_bd.hex_08.Thm_GlobalTheory_T_typeFn_period_exist_moduli_nonempty
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_0a.hex_25.Thm_GlobalTheory_UU_TowerEx_exists_transition
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2c.hex_d4.Thm_P2M_GlobalTheory_T_moduliScheme_levelMaps_heckePoints__666545b31d36
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain IsLocalRing ReciprocityTheory.ChartRestriction.G.Geo.Tor
  Formalism.L2.Pj GlobalTheory.Models
open GlobalTheory GlobalTheory.LocalData GlobalTheory.LocalData.Towers
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {D : Datum H}
namespace GlobalTheory.LocalData.Towers
theorem _root_.solution {Xo : ∀ l : Level H, Moduli D l} (S : System Xo) (hD : 1 ≤ D.p + D.q) (l : Level H)
    (c : Coeff l) {p : ℕ} (hp : p.Prime) (hg : l.GoodAt p) : ∃ Tw : PointsOfFlagModel.Tower p (Xo l) c, PointsOfFlagModel.TowerAt Tw := by
  have hN := (GlobalTheory.T.moduliScheme_levelMaps_heckePoints'.2 E H D hD).1
  have hne : ∀ (l : Level H) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model (Xo l) c β),
      Nonempty Y.X := fun l c O _ β Y =>
    ((GlobalTheory.T.typeFn_period_exist_moduli_nonempty E H D).2.2 GlobalTheory.T.cmModuli_consequence_of_abelianSchemeLaws hD l (Xo l) c).map fun x => Y.j x
  let lv : ℕ → Level H := fun n => deeper l (p ^ n) (pow_pos hp.pos n)
  choose cN hcN using fun n => exists_coeff_ge c (lv n)
  choose W hW hWe using fun v : PointsOfFlagModel.abelian₂ p c => exists_valuationSubring c p v.1 v.2
  choose WN hWN hWNe using fun n (w : PointsOfFlagModel.abelian₂ p (cN n)) => exists_valuationSubring (cN n) p w.1 w.2
  refine ⟨{ O := fun v => c.V (W v)
            β := fun v => (c.V (W v)).subtype
            Y := fun v => S.Y p (W v) hp (hW v) ⟨l, c, hg⟩
            lvN := lv
            XoN := fun n => Xo (lv n)
            cN := cN
            ON := fun n w => (cN n).V (WN n w)
            βN := fun n w => ((cN n).V (WN n w)).subtype
            YN := fun n w => S.Y p (WN n w) hp (hWN n w) ⟨lv n, cN n, hg⟩ },
    fun v => ⟨baseAt_of_eq (hWe v), hne _ _ _ _ _⟩,
    fun n => ⟨dvd_deeper l _ (pow_pos hp.pos n), dvd_rfl, fun w => ⟨⟨baseAt_of_eq (hWNe n w), hne _ _ _ _ _⟩, ?_⟩⟩⟩
  obtain ⟨v, hv, hve⟩ := GlobalTheory.GlobalModelGuards.exists_prime_eq c (WN n w) p hp (hWN n w)
  rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at hve
  exact ⟨⟨v, hv⟩, exists_transition S hN hp (hW ⟨v, hv⟩) (hWN n w) ⟨l, c, hg⟩ ⟨lv n, cN n, hg⟩ (dvd_deeper l _ (pow_pos hp.pos n))
    (hcN n) ((hWe ⟨v, hv⟩).trans hve)⟩
end GlobalTheory.LocalData.Towers
