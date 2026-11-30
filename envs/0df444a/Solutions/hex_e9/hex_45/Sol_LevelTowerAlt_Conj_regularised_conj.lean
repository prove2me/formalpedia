-- Prove2me | solution 1 for LevelTowerAlt.Conj.regularised_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:47:53.050887+00:00
-- url     : https://prove2.me/submissions/ab65e545-b875-4a8f-ab9f-f3a95d028823

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_a0.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_RegMaxReindex
import Definitions.hex_8f.hex_14.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_VerticalFactorSmoothHermitianMetricStatement
import Definitions.hex_b7.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightDominatesEventuallyStatement
import Definitions.hex_37.hex_7e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_TiedSettingSymmetricCharts
import Theorems.hex_3b.hex_d9.Thm_LevelTowerAlt_Conj_molli_star
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_37.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_Regular_regMax_comp_equiv_0d69f3f85194
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open LevelTowerAlt LevelTowerAlt.Conj
open MeasureTheory Metric
open ReciprocityTheory.AnForm.A (Mollifier molli regMax)
open GroundTheory.Heights₂.Heights.Regular
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {D : ComponentData II Ψ K J Ω W} {M : XModel D}
namespace LevelTowerAlt.Conj
theorem _root_.solution (B : BoundedPshData M.atlas) (κ : Equiv.Perm (Fin B.N))
    (hS : SymmCharts M B.toPotentialCharts κ) (ρ : Mollifier D.n) (hρ : ∀ v, ρ.toFun (star v) = ρ.toFun v)
    (ct : Fin B.N → M.Xc → ℝ)
    (hη : ∀ j, ∀ z ∈ mcPts (mCoordIdeal D.y), ct (κ j) (M.proj (conjVec z)) = ct j (M.proj z))
    (hph : ∀ z ∈ mcPts (mCoordIdeal D.y), B.ph (M.proj (conjVec z)) = B.ph (M.proj z)) {t : ℝ} (ht : 0 < t)
    (hm : ∀ j, ∀ x ∈ B.mid j, closedBall (B.chart j x) t ⊆ (B.chart j).target) (ε : ℝ)
    {z : (Σ k, J k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal D.y)) :
    B.regularised ρ t ε ct (M.proj (conjVec z)) = B.regularised ρ t ε ct (M.proj z) := by
  classical
  have hκκ := hS.1
  have hsym := hS.2.2
  unfold BoundedPshData.regularised PotentialCharts.glue
  congr 1
  let e : {j // M.proj z ∈ B.mid j} ≃ {j // M.proj (conjVec z) ∈ B.mid j} :=
    { toFun := fun j => ⟨κ j, (hsym j z hz).2.1.mpr j.2⟩
      invFun := fun j => ⟨κ j, by
        have := (hsym (κ j) z hz).2.1
        rw [hκκ] at this
        exact this.mp j.2⟩
      left_inv := fun j => Subtype.ext (hκκ j)
      right_inv := fun j => Subtype.ext (hκκ j) }
  have hterm : ∀ j : {j // M.proj z ∈ B.mid j},
      B.phReg ρ t (κ j) (M.proj (conjVec z)) + 4 * ε * ct (κ j) (M.proj (conjVec z)) =
      B.phReg ρ t j (M.proj z) + 4 * ε * ct j (M.proj z) := by
    intro j
    rw [hη j z hz]
    congr 1
    have hsrc : M.proj z ∈ (B.chart j).source := B.closure_mid j (subset_closure j.2)
    have hch := (hsym j z hz).2.2.2 hsrc
    unfold BoundedPshData.phReg BoundedPshData.smoothed
    rw [hch, hS.2.1 j]
    have hu : ∀ v ∈ closedBall ((B.chart j) (M.proj z)) t, B.u (κ j) (star v) = B.u j v := by
      intro v hv
      have hvt : v ∈ (B.chart j).target := hm j (M.proj z) j.2 hv
      obtain ⟨z', hz', hpz⟩ := M.surj ((B.chart j).symm v)
      have hsrc' : M.proj z' ∈ (B.chart j).source := by
        rw [hpz]
        exact (B.chart j).map_target hvt
      have hc2 := (hsym j z' hz').2.2.2 hsrc'
      have hsrcκ : M.proj (conjVec z') ∈ (B.chart (κ j)).source := (hsym j z' hz').1.mpr hsrc'
      have e1 : (B.chart j) (M.proj z') = v := by
        rw [hpz]
        exact (B.chart j).right_inv hvt
      have hsymm : (B.chart (κ j)).symm (star v) = M.proj (conjVec z') := by
        rw [← e1, ← hc2]
        exact (B.chart (κ j)).left_inv hsrcκ
      unfold BoundedPshData.u PotentialCharts.chartFun
      rw [hS.2.1 j v, hsymm, hph z' hz', hpz]
    rw [molli_star ρ hρ ht hu]
  convert (regMax_comp_equiv e ε (fun j : {j // M.proj (conjVec z) ∈ B.mid j} =>
    B.phReg ρ t j (M.proj (conjVec z)) + 4 * ε * ct j (M.proj (conjVec z)))).symm using 2
  funext j
  exact (hterm j).symm
end LevelTowerAlt.Conj
