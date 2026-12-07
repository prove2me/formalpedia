-- Prove2me | solution 1 for GlobalTheory.TypeRec.exists_comp_irrSm_param_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:24:11.253484+00:00
-- url     : https://prove2.me/submissions/974e8f33-754a-45cf-8adf-fe3a767c5b61

import Definitions.hex_c5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTypeComponents
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_c9.hex_45.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_IsRc
import Definitions.hex_fe.hex_7e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HeckeOpen
import Definitions.hex_3f.hex_f8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ExistsIsRc
import Definitions.hex_6f.hex_50.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_IsRecTOfIsRec
import Definitions.hex_5c.hex_bb.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ExistsCompIrrSmParam
import Theorems.hex_3d.hex_98.Thm_Formalism_HN_satR
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_cf.hex_f2.Thm_GlobalTheory_TypeRec_Model_irrSm_pull
import Theorems.hex_e8.hex_af.Thm_GlobalTheory_TypeRec_Model_locR_eq_rc_of_isRc_and_true_reading
import Theorems.hex_f9.hex_37.Thm_GlobalTheory_TypeRec_exists_isComp_of_rowDepth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.TypeRec GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
attribute [local instance] GlobalTheory.TypeRec.factG
open GlobalTheory GlobalTheory.TypeRec
namespace GlobalTheory.TypeRec
theorem _root_.solution (hL : _root_.UpperTheory.Zero.LLC.RecTExists) (D : D7) (T : GlobalTheory.RowTie.WDTie D.nd D.naut)
    (I : Ident D) (rc : GlobalTheory.SerSys.Corr D) (hrc : _root_.GlobalTheory.TypeRec.IsSeriesCorrespondence hL T I rc) (Rw : GlobalTheory.HeightCounting.RowSide D)
    (rep : D.what₂.FT → NG.FinTyp D.host.E D.R.r)
    (h1 : _root_.GlobalTheory.HeightCounting.RepresentationParametersHold hL D rep (fun σ w => T.e w (Rw.locR σ w)) Rw.satR) (h2 : GlobalTheory.HeightCounting.RowDepth D rep) :
    ∃ cp : GlobalTheory.GoodTypes.Comp D, IsComp I rep cp ∧
      ∀ σ k v, IrrSm (cp σ k v) ∧ Rw.locR σ (D.naut.plGw k v) = rc k v D.R.r (cp σ k v) := by
  obtain ⟨cp, hc⟩ := exists_isComp_of_rowDepth I rep h2
  refine ⟨cp, hc, fun σ k v => ⟨?_, _root_.GlobalTheory.TypeRec.Model.locR_eq_rc_of_isRc_and_true_reading hrc hc h1 σ k v⟩⟩
  obtain ⟨s, hs, τ, -, e⟩ := hc σ k v
  rw [e]
  exact Model.irrSm_pull I k v τ
end GlobalTheory.TypeRec
