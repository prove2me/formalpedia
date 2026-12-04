-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBE.orbJ_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:43:50.246373+00:00
-- url     : https://prove2.me/submissions/9d92523e-377a-471d-a0ee-1a48ddbc8462

import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Theorems.hex_c7.hex_42.Thm_Formalism_FourierDecayAlt_P_PBE_orbJ_dom
import Theorems.hex_67.hex_8c.Thm_Formalism_FourierDecayAlt_P_B5_ae_inSS
import Theorems.hex_70.hex_2a.Thm_Formalism_FourierDecayAlt_P_B6_ae_inSS
import Theorems.hex_8e.hex_5c.Thm_Formalism_FourierDecayAlt_P_B7_ae_inSS
import Theorems.hex_67.hex_e8.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_smul
import Theorems.hex_62.hex_9d.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_ae_inSS
import Theorems.hex_c6.hex_59.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_exists_rho
import Theorems.hex_7d.hex_8e.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_haar_good
import Theorems.hex_b6.hex_8f.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_u_inj
import Theorems.hex_09.hex_2d.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_u_lstg
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_6d.hex_12.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_smul
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_b0.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_smul
import Theorems.hex_94.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_smul
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_b6.hex_bc.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_smul
import Theorems.hex_e2.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_smul
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_6d.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_smul
import Theorems.hex_5f.hex_1e.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_smul
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_05.hex_be.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_const_smul
import Theorems.hex_5d.hex_bc.Thm_Formalism_FourierDecayAlt_P_TBBx2_ae_inSS
import Theorems.hex_b9.hex_8d.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_smul
import Theorems.hex_3e.hex_cc.Thm_Formalism_FourierDecayAlt_P_orbital_integral_indep_choice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBE
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
namespace Formalism.FourierDecayAlt.P.PBE
theorem _root_.solution : ∃ c₃ : ℝ, ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq) (γ : B.Mat k r)
    (w : Equiv.Perm (Fin (r + 1))) (d : Fin (r + 1) → ℂ) (A : ℝ),
    γ ∈ B.GV k r → (∀ a, d a ≠ 0) → Zhat k r Bs.z Bs.z' γ = C2.monoP w d →
    0 < Gf k r Bs.z Bs.z' γ → C6.IsRelevant Bs γ →
    c₃ * ((r : ℝ) + 1) ^ 2 * ((r : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) + 1) ≤ A →
    ∀ (H : ℕ → B.Mat k r → (Wq →L[ℂ] Wp)) (H₀ : B.Mat k r → (Wq →L[ℂ] Wp)) (cF : ℝ), 0 ≤ cF →
      (∀ n, AEStronglyMeasurable (D.orbIntegrand Bs γ (H n)) Bs.μSS) →
      AEStronglyMeasurable (D.orbIntegrand Bs γ H₀) Bs.μSS →
      (∀ n p, Bs.inSS p → ‖H n (B.sgs p γ)‖ ≤ cF * B.gN (B.sgs p γ) ^ (-A)) →
      (∀ p, Bs.inSS p → ‖H₀ (B.sgs p γ)‖ ≤ cF * B.gN (B.sgs p γ) ^ (-A)) →
      (∀ p, Bs.inSS p → Tendsto (fun n => H n (B.sgs p γ)) atTop (𝓝 (H₀ (B.sgs p γ)))) →
      Tendsto (fun n => D.orbJ Bs γ (D.muR Bs γ w) (H n)) atTop (𝓝 (D.orbJ Bs γ (D.muR Bs γ w) H₀)) := by
  obtain ⟨c₃, hc₃⟩ := orbJ_dom
  refine ⟨c₃, ?_⟩
  intro k r Wp Wq _ _ _ _ Bs γ w d A hγ hd hZ hpos hrel hA H H₀ cF hcF hm hm₀ hb hb₀ hlim
  obtain ⟨θ, maj, hθ, hmaj, hdom⟩ := hc₃ k r Wp Wq Bs γ w d A hγ hd hZ hpos hA
  have hG : P.Dx2.Rad.Good Bs γ w d := ⟨P.Dx2.Rad.exists_rho Bs hγ hpos hd hZ, P.Dx2.Rad.u_inj Bs hγ hpos hd hZ,
    fun ρ hρ => P.Dx2.Rad.u_lstg Bs hγ hpos hd hZ hρ⟩
  have hR := P.Dx2.Rad.haar_good Bs hγ hd hG
  have hInt : ∀ G : B.Mat k r → (Wq →L[ℂ] Wp), AEStronglyMeasurable (D.orbIntegrand Bs γ G) Bs.μSS →
      (∀ p, Bs.inSS p → ‖G (B.sgs p γ)‖ ≤ cF * B.gN (B.sgs p γ) ^ (-A)) →
      Integrable (fun p => θ p • D.orbIntegrand Bs γ G p) Bs.μSS := fun G hGm hGb =>
    Integrable.mono' (hmaj.const_mul cF) (hθ.1.aestronglyMeasurable.smul hGm) (hdom G cF hcF hGb)
  have hEq : ∀ G : B.Mat k r → (Wq →L[ℂ] Wp), AEStronglyMeasurable (D.orbIntegrand Bs γ G) Bs.μSS →
      (∀ p, Bs.inSS p → ‖G (B.sgs p γ)‖ ≤ cF * B.gN (B.sgs p γ) ^ (-A)) →
      D.orbJ Bs γ (D.muR Bs γ w) G = ∫ p, θ p • D.orbIntegrand Bs γ G p ∂Bs.μSS := by
    intro G hGm hGb
    have hex : ∃ θ', D.IsNormCut Bs γ (D.muR Bs γ w) θ' ∧
        Integrable (fun p => θ' p • D.orbIntegrand Bs γ G p) Bs.μSS := ⟨θ, hθ, hInt G hGm hGb⟩
    unfold D.orbJ
    rw [dif_pos hex]
    exact P.orbital_integral_indep_choice k r Wp Wq Bs γ (D.muR Bs γ w) hrel hR G _ θ hex.choose_spec.1 hθ
      hex.choose_spec.2 (hInt G hGm hGb)
  have e1 : (fun n => D.orbJ Bs γ (D.muR Bs γ w) (H n)) =
      fun n => ∫ p, θ p • D.orbIntegrand Bs γ (H n) p ∂Bs.μSS := funext fun n => hEq _ (hm n) (hb n)
  rw [e1, hEq _ hm₀ hb₀]
  refine tendsto_integral_of_dominated_convergence (fun p => cF * maj p)
    (fun n => hθ.1.aestronglyMeasurable.smul (hm n)) (hmaj.const_mul cF) (fun n => hdom (H n) cF hcF (hb n)) ?_
  filter_upwards [P.Dx2.OrbJ.ae_inSS Bs] with p hp
  have hc : Continuous (fun X : Wq →L[ℂ] Wp => θ p • (B.xiTau Bs (1, 1) p •
      (Bs.π (Matrix.of p.1.1)).comp (X.comp (Bs.π' (Matrix.of p.2.1)⁻¹)))) :=
    ((continuous_const.clm_comp (continuous_id.clm_comp continuous_const)).const_smul (B.xiTau Bs (1, 1) p)).const_smul (θ p)
  exact (hc.tendsto _).comp (hlim p hp)
end Formalism.FourierDecayAlt.P.PBE
