-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.ae_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:44:34.293465+00:00
-- url     : https://prove2.me/submissions/045ce54e-4fe1-4987-b134-fdaa93f0d891

import Definitions.hex_32.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_NonarchFiniteAdeleRing
import Definitions.hex_74.hex_ce.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_StabClosed
import Definitions.hex_aa.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterOfIdeleClass
import Definitions.hex_66.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TensorIdeleNormalizedAbsIdeleHalfAtInfinity
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_4d.hex_8a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_AeFacts
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cf.hex_93.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_adele
import Theorems.hex_67.hex_7f.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_adele
import Theorems.hex_3c.hex_e5.Thm_GlobalTheory_HeckeBridge_exists_tensor_adele_equiv
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_9c.hex_7c.Thm_GroundTheory_Automorphic_AdelicGLn_locallyCompactSpace
import Theorems.hex_f1.hex_7e.Thm_PositivityTheory_ThKEnd_Two_cusp_of
import Theorems.hex_24.hex_93.Thm_PositivityTheory_ThKEnd_Two_lat_of
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open scoped TensorProduct NNReal Matrix MatrixGroups Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEnd.Grp
open GlobalTheory.Eis.Conv (halfE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {d : ℕ}
namespace PositivityTheory.ThKEnd.Two
theorem _root_.solution (h : IsCMExt F E σ) : LocallyCompactSpace (AE F E) ∧ SecondCountableTopology (AE F E) ∧
    Cusp (Matrix.SpecialLinearGroup.map (n := Fin 2) (inclR (F := F) (E := E) (AF F))).range uni (dia (halfE F E)⁻¹) ∧
    Lat ((inclR (F := F) (E := E) (AF F)).toAddMonoidHom.toMultiplicative).range := by
  obtain ⟨Φ, j, h1, h2, h3, h4⟩ := GlobalTheory.HeckeBridge.exists_tensor_adele_equiv F E σ h
  have := GlobalTheory.AdelicUnitaryTop.locallyCompact_adele E
  have := GlobalTheory.AdelicUnitaryTop.secondCountable_adele E
  let e : AE F E ≃ₜ AdeleRing (𝓞 E) E := ⟨Φ.toEquiv, h1, h2⟩
  have hi : ∀ x, Φ (inclR (F := F) (AF F) x) = algebraMap E _ x := fun x => (h4 _).trans (Prod.ext (h3 x) (by
    change GlobalTheory.AdeleBaseChange.adMap F E 1 * algebraMap E _ x = algebraMap E _ x
    rw [map_one, one_mul]))
  refine ⟨e.isClosedEmbedding.locallyCompactSpace, e.secondCountableTopology, cusp_of Φ h1 h2 hi ?_ ?_, lat_of Φ h1 h2 hi⟩
  · rw [inv_inv, h4]
    change (2 : InfiniteAdeleRing E) * j (algebraMap F (Ainf F ⊗[F] E) 2⁻¹) = 1
    rw [← map_ofNat j, ← map_mul, ← map_ofNat (algebraMap F (Ainf F ⊗[F] E)), ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one, map_one]
  · rw [inv_inv, h4]
    exact map_one (finAdEquiv F E)
end PositivityTheory.ThKEnd.Two
