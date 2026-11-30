-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitInf.splitAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:40:01.345719+00:00
-- url     : https://prove2.me/submissions/7b348090-051f-410b-8713-e39b302f75f1

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_d3.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCornerGL
import Theorems.hex_4f.hex_95.Thm_GlobalTheory_CompanionTheory_SplitInf_map_twCent_prod
import Theorems.hex_d8.hex_57.Thm_GlobalTheory_CompanionTheory_SplitInf_splitE_theta
import Theorems.hex_ee.hex_ef.Thm_GlobalTheory_CompanionTheory_SplitInf_haar_split
import Theorems.hex_d0.hex_cd.Thm_GlobalTheory_CompanionTheory_SplitInf_continuous_cV
import Theorems.hex_a6.hex_4b.Thm_GlobalTheory_CompanionTheory_SplitInf_continuous_mapGL
import Theorems.hex_da.hex_53.Thm_GlobalTheory_CompanionTheory_SplitInf_continuous_embInf
import Theorems.hex_84.hex_1c.Thm_GlobalTheory_CompanionTheory_SplitInf_cV_embInf_self
import Theorems.hex_b8.hex_5c.Thm_GlobalTheory_CompanionTheory_SplitInf_embInf_comm
import Theorems.hex_d7.hex_e3.Thm_GlobalTheory_CompanionTheory_SplitInf_cV_thetaA
import Theorems.hex_8d.hex_6c.Thm_GlobalTheory_CompanionTheory_SplitInf_thetaA_embInf
import Theorems.hex_1e.hex_4a.Thm_GlobalTheory_CompanionTheory_SplitInf_cV_ratGL
import Theorems.hex_67.hex_75.Thm_GlobalTheory_CompanionTheory_SplitInf_locallyCompact_GL
import Theorems.hex_7c.hex_d4.Thm_GlobalTheory_CompanionTheory_SplitInf_secondCountable_GL
import Theorems.hex_cf.hex_93.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_adele
import Theorems.hex_67.hex_7f.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_adele
import Theorems.hex_be.hex_6e.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_adeleRing_numberField
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitInf
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.SplitInf
theorem _root_.solution : PositivityTheory.Rg.BcB.D4.SplitAt := by
  intro E _ _ _ n v _ _ μ _
  haveI : LocallyCompactSpace (Ad E) := GlobalTheory.AdelicUnitaryTop.locallyCompact_adele E
  haveI : SecondCountableTopology (Ad E) := GlobalTheory.AdelicUnitaryTop.secondCountable_adele E
  haveI : T2Space (Ad E) := GlobalTheory.AdelicUnitaryTop.t2Space_adeleRing_numberField E
  haveI : LocallyCompactSpace (GA E n) := locallyCompact_GL
  haveI : SecondCountableTopology (GA E n) := secondCountable_GL
  haveI : LocallyCompactSpace (GL (Fin n) ℂ) := locallyCompact_GL
  haveI : SecondCountableTopology (GL (Fin n) ℂ) := secondCountable_GL
  letI mH : MeasurableSpace (GL (Fin n) ℂ) := borel _
  haveI bH : BorelSpace (GL (Fin n) ℂ) := ⟨rfl⟩
  let p : GA E n →* GL (Fin n) ℂ := GeneralLinearGroup.map (cV v)
  let s : GL (Fin n) ℂ →* GA E n := embInf n v
  have hp : Continuous p := continuous_mapGL _ (continuous_cV v)
  have hs : Continuous s := continuous_embInf v
  have hps : ∀ y, p (s y) = y := cV_embInf_self v
  have hc : ∀ y, ∀ k ∈ p.ker, s y * k = k * s y := embInf_comm v
  have hcl : IsClosed (p.ker : Set (GA E n)) := by
    have : (p.ker : Set (GA E n)) = p ⁻¹' {1} := rfl
    rw [this]
    exact isClosed_singleton.preimage hp
  haveI lK : LocallyCompactSpace p.ker := hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI sK : SecondCountableTopology p.ker := TopologicalSpace.Subtype.secondCountableTopology _
  letI mK : MeasurableSpace p.ker := borel _
  haveI bK : BorelSpace p.ker := ⟨rfl⟩
  have hθ : ∀ g, p (thetaA E n g) = thetaR (starRingEnd ℂ) n (p g) := cV_thetaA v
  have hθ' : ∀ y, thetaA E n (s y) = s (thetaR (starRingEnd ℂ) n y) := thetaA_embInf v
  obtain ⟨μ₁, μ₂, h1, h2, h3⟩ := haar_split (splitC p s hps hc hp hs) μ
  refine ⟨p.ker, inferInstance, inferInstance, inferInstance, lK, sK, mK, bK, mH, bH,
    splitC p s hps hc hp hs, μ₁, μ₂, endK p (thetaA E n) (thetaR (starRingEnd ℂ) n) hθ, h1, h2, h3, fun _ => rfl, ?_, ?_, ?_⟩
  · intro y
    refine Prod.ext (hps y) (Subtype.ext ?_)
    change s y * (s (p (s y)))⁻¹ = 1
    rw [hps, mul_inv_cancel]
  · exact splitE_theta p s hps hc _ _ hθ hθ'
  · intro d
    have h := map_twCent_prod (splitE p s hps hc) (thetaA E n) (thetaR (starRingEnd ℂ) n)
      (endK p (thetaA E n) (thetaR (starRingEnd ℂ) n) hθ) (splitE_theta p s hps hc _ _ hθ hθ') (ratGL E n d)
    have h4 : (splitE p s hps hc (ratGL E n d)).1 = PositivityTheory.Rg.BcB.D4.locGL v d := cV_ratGL v d
    rw [h4] at h
    exact h
end GlobalTheory.CompanionTheory.SplitInf
