-- Prove2me | solution 1 for GlobalTheory.PackGlob.haar_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:39:49.837195+00:00
-- url     : https://prove2.me/submissions/4d790d33-e24a-4b52-a72d-a1561381f5b1

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_16.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_Adapted
import Definitions.hex_0d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryEmbeddingStabilizer
import Definitions.hex_20.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralRealUnitaryHaarEqProdUpqHaar
import Definitions.hex_02.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealVectorsAllPlacesOfLocalData
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_cb.hex_50.Thm_Formalism_IndefR_Eqv_isInfFam_thetaC
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_66.hex_30.Thm_GlobalTheory_HaarReal_ofFr_eqv
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_5c.hex_cd.Thm_GlobalTheory_NormSum_Pair_eqv
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_35.hex_ab.Thm_GlobalTheory_T_adelicUnitary_realPoints_structure_realPlaces
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PackGlob
open GlobalTheory.PackLoc
variable {D : D7}
namespace GlobalTheory.PackGlob
theorem _root_.solution {Y : HSp D} {S' : D.what₂.Tau → SPar} (M₀ : DSModel Y S') {θ : InfFam D} (hθ : IsInfFam θ)
    (m : Measure (GinfC Y)) (hm : m.IsHaarMeasure) : ∃ κ : ℝ, 0 < κ ∧ ∀ (𝕜 : Type) [RCLike 𝕜]
      (F : D.what₂.Tau → Matrix (Fin Y.rank) (Fin Y.rank) ℂ → 𝕜),
      ((∀ τ, Integrable (fun u => F τ (ptY M₀ τ u)) (Formalism.REAL.muG (M₀.ε τ))) →
        Integrable (fun h : GinfC Y => ∏ τ, F τ (GlobalTheory.SepPer.cmp θ τ (h : GA D Y))) m) ∧
      ∫ h : GinfC Y, ∏ τ, F τ (GlobalTheory.SepPer.cmp θ τ (h : GA D Y)) ∂m =
        κ • ∏ τ, ∫ u, F τ (ptY M₀ τ u) ∂(Formalism.REAL.muG (M₀.ε τ)) := by
  classical
  have hth : θ = Formalism.IndefR.Eqv.thetaC D := (GlobalTheory.T.adelicUnitary_realPoints_structure_realPlaces D).1 θ _ hθ (Formalism.IndefR.Eqv.isInfFam_thetaC D)
  let e := GlobalTheory.HaarReal.eqv M₀
  let eM : GinfC Y ≃ᵐ (∀ τ, Formalism.REAL.UJ (M₀.ε τ)) := e.toHomeomorph.toMeasurableEquiv
  have hc : ∀ (g : GinfC Y) τ, GlobalTheory.SepPer.cmp θ τ (g : GA D Y) = ptY M₀ τ (eM g τ) := by
    intro g τ
    rw [hth]
    exact (GlobalTheory.HaarReal.ofFr_eqv M₀ g τ).symm
  let μP : Measure (∀ τ, Formalism.REAL.UJ (M₀.ε τ)) := Measure.pi fun τ => Formalism.REAL.muG (M₀.ε τ)
  have hmapE : m.map e = Measure.haarScalarFactor (m.map e) μP • μP := Measure.isMulLeftInvariant_eq_smul_of_regular (Measure.map (⇑e) m) μP
  have hmapM : m.map eM = Measure.haarScalarFactor (m.map e) μP • μP := hmapE
  refine ⟨(Measure.haarScalarFactor (m.map e) μP : ℝ), by exact_mod_cast Measure.haarScalarFactor_pos_of_isHaarMeasure _ _, ?_⟩
  intro 𝕜 _ F
  have hP : ∀ g : GinfC Y, (∏ τ, F τ (GlobalTheory.SepPer.cmp θ τ (g : GA D Y))) =
      (fun x : (∀ τ, Formalism.REAL.UJ (M₀.ε τ)) => ∏ τ, F τ (ptY M₀ τ (x τ))) (eM g) := fun g =>
    Finset.prod_congr rfl fun τ _ => congrArg (F τ) (hc g τ)
  refine ⟨fun hF => ?_, ?_⟩
  · have h1 : Integrable (fun x : (∀ τ, Formalism.REAL.UJ (M₀.ε τ)) => ∏ τ, F τ (ptY M₀ τ (x τ))) μP :=
      Integrable.fintype_prod_dep (f := fun τ u => F τ (ptY M₀ τ u)) hF
    have h2 : Integrable (fun x : (∀ τ, Formalism.REAL.UJ (M₀.ε τ)) => ∏ τ, F τ (ptY M₀ τ (x τ))) (m.map eM) := by
      rw [hmapM]
      exact h1.smul_measure_nnreal
    exact (integrable_congr (ae_of_all _ hP)).2 ((integrable_map_equiv eM (fun x : (∀ τ, Formalism.REAL.UJ (M₀.ε τ)) => ∏ τ, F τ (ptY M₀ τ (x τ)))).1 h2)
  · calc ∫ g : GinfC Y, ∏ τ, F τ (GlobalTheory.SepPer.cmp θ τ (g : GA D Y)) ∂m
        = ∫ g : GinfC Y, (fun x : (∀ τ, Formalism.REAL.UJ (M₀.ε τ)) => ∏ τ, F τ (ptY M₀ τ (x τ))) (eM g) ∂m :=
          integral_congr_ae (ae_of_all _ hP)
      _ = ∫ x, ∏ τ, F τ (ptY M₀ τ (x τ)) ∂(m.map eM) := (integral_map_equiv eM (fun x : (∀ τ, Formalism.REAL.UJ (M₀.ε τ)) => ∏ τ, F τ (ptY M₀ τ (x τ)))).symm
      _ = (Measure.haarScalarFactor (m.map e) μP) • ∫ x, ∏ τ, F τ (ptY M₀ τ (x τ)) ∂μP := by
          rw [hmapM, integral_smul_nnreal_measure]
      _ = _ := by
          rw [integral_fintype_prod_eq_prod (f := fun τ u => F τ (ptY M₀ τ u)), NNReal.smul_def]
end GlobalTheory.PackGlob
