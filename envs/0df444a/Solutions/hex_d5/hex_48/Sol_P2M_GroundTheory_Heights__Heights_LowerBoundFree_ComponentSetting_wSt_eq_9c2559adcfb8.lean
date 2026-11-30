-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_ComponentSetting_wSt_eq_9c2559adcfb8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:20:56.14513+00:00
-- url     : https://prove2.me/submissions/035d7f90-6056-4f02-8105-5a6228b18403

import Mathlib
import Definitions.hex_38.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsTpIntegrandLimit
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
import Definitions.hex_1f.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBoundaryPtsNull
import Definitions.hex_d9.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_RegWeightLimits
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_60.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTpIntegrandLimit
import Theorems.hex_6d.hex_02.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_log_metric_factor_67655a4f4840
import Theorems.hex_c5.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_log_hermOfFun_h_913a3bcfeff3
import Theorems.hex_ed.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_proof_6391c2b346d6
import Theorems.hex_b9.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsPotLaplacian_proof_8f110261dda5
import Theorems.hex_46.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_InvDerivDecay_proof_df326dbb8b19
import Theorems.hex_c2.hex_98.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LaplacianDecayZero_proof_0954bde49798
import Theorems.hex_28.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LaplacianLogGrowth_proof_9994d7304fbb
import Theorems.hex_23.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ProjLineAmple_proof_144eb0aa8e30
import Theorems.hex_61.hex_05.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_proof_98f7e1cbdfbe
import Theorems.hex_a8.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_exists_eq_smul_orbitRep_d4893c86613a
import Theorems.hex_89.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_log_ratio_torusSmul_73e9d9b412a1
import Theorems.hex_3a.hex_51.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_smoothRepConj_h_648a407c6327
import Theorems.hex_2b.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_smoothRep_h_a567715cdacf
import Theorems.hex_6b.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedGlue_proof_d6b5ddec5d81
import Theorems.hex_c9.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedRegularisation_proof_73a4e2c90db9
import Theorems.hex_f5.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_Regular_GlueRegularised_proof_be8bfe7e35e8
import Theorems.hex_98.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mcPts_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Set
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]
omit [DecidableEq Ψ]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace ComponentSetting
theorem _root_.solution (X : ComponentSetting D O Lt) (B p q : ℕ) (hq : 1 ≤ q)
    (t t' : ℝ) {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal D.y)) :
    X.wSt B p q t t' z = (Real.log (X.S'.ref.h z) - Real.log (X.S.ref.h z)) +
      X.S'.bregWeight t' (X.M.proj z) - X.S.regWeight t (X.M.proj z) := by
  obtain ⟨c, hc, hzc⟩ := exists_eq_smul_orbitRep z
  have hJ : IsMultiHomogIdeal (mCoordIdeal D.y) := D.arith.2.1.2.1
  have hweq : (fun p : Σ k, ι k => (c p.1)⁻¹ * z p) = orbitRep z := by
    funext p'
    have e : z p' = c p'.1 * orbitRep z p' := congrFun hzc p'
    rw [e, ← mul_assoc, inv_mul_cancel₀ (hc _), one_mul]
  have hw : orbitRep z ∈ mcPts (mCoordIdeal D.y) := by
    rw [← hweq]
    exact mcPts_smul hJ (fun k => (c k)⁻¹) (fun k => inv_ne_zero (hc k)) hz
  have hproj : X.M.proj (orbitRep z) = X.M.proj z := (X.M.fibre _ hw z hz).2 ⟨c, hc, hzc⟩
  have hVpos : 0 < ∏ p' ∈ D.SB B, D.vertFactor p' (orbitRep z) :=
    Finset.prod_pos fun p' hp' => VertFactorPos.proof _ _ _ _ _ _ D p' (Finset.mem_filter.1 hp').1 _ hw
  have hA : 0 < D.A'.h (orbitRep z) := D.A'.pos _ hw.1
  have h0' : 0 < X.S'.ref.h (orbitRep z) := X.S'.ref.pos _ hw.1
  have h0 : 0 < X.S.ref.h (orbitRep z) := X.S.ref.pos _ hw.1
  have hdeg : X.S'.ref.a = X.S.ref.a := by rw [X.S'.ref_deg, X.S.ref_deg]; rfl
  have hratio := log_ratio_torusSmul X.S'.ref X.S.ref hdeg c hc hw.1
  rw [← hzc] at hratio
  have hMU : (X.MUq B p q t').h z = (hermOfFun ι ((q : ℤ) • muTwDeg X.H B + (p : ℤ) • D.a') fun z =>
      (X.S'.ref.h z * Real.exp (X.S'.bregWeight t' (X.M.proj z))) ^ q *
        (∏ p' ∈ D.SB B, D.vertFactor p' z) ^ q * D.A'.h z ^ p).h z := smoothRepConj_h _ hz
  have hN : (X.NbarQ B p q t).h z = (hermOfFun ι ((q : ℤ) • muTwDeg X.H B + (p : ℤ) • D.a') fun z =>
      (X.S.ref.h z * Real.exp (X.S.regWeight t (X.M.proj z))) ^ q *
        (∏ p' ∈ D.SB B, D.vertFactor p' z) ^ q * D.A'.h z ^ p).h z := smoothRep_h _ hz
  have hF₁ := log_metric_factor h0' hVpos hA q p (s := X.S'.bregWeight t' (X.M.proj (orbitRep z)))
  have hF₂ := log_metric_factor h0 hVpos hA q p (s := X.S.regWeight t (X.M.proj (orbitRep z)))
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  unfold ComponentSetting.wSt
  rw [hMU, hN, log_hermOfFun_h _ _ hz.1 hw.1 (by positivity), log_hermOfFun_h _ _ hz.1 hw.1 (by positivity),
    hF₁, hF₂, hproj, hratio]
  field_simp
  ring
end ComponentSetting
end GroundTheory.Heights₂.Heights.LowerBoundFree
