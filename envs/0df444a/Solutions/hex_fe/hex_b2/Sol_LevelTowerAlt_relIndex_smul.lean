-- Prove2me | solution 1 for LevelTowerAlt.relIndex_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:07:32.934183+00:00
-- url     : https://prove2.me/submissions/9c6c1e17-07fd-4a89-bab4-51795b224492

import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_3b.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeDetIdeal
import Definitions.hex_a4.hex_49.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherFurther
import Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
import Theorems.hex_57.hex_6e.Thm_LevelTowerAlt_relIndex_smul_free
import Theorems.hex_ba.hex_86.Thm_LevelTowerAlt_Sub_trans
import Theorems.hex_db.hex_8c.Thm_LevelTowerAlt_smul_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights
open scoped Pointwise
set_option linter.unusedSectionVars false
variable {L V : Type} [Field L] [NumberField L] [AddCommGroup V] [Module L V] [Module (𝓞 L) V]
  [IsScalarTower (𝓞 L) L V]
namespace LevelTowerAlt
theorem _root_.solution {n : ℕ} {b : Fin n → V} (hb : LinearIndependent L b) (𝔞 : Ideal (𝓞 L)) (h𝔞 : 𝔞 ≠ ⊥)
    {M : Submodule (𝓞 L) V} (h1 : Sub M (Submodule.span (𝓞 L) (Set.range b)))
    (h2 : Sub (Submodule.span (𝓞 L) (Set.range b)) M) :
    (𝔞 • M).toAddSubgroup.relIndex M.toAddSubgroup ≠ 0 ∧
      (𝔞 • M).toAddSubgroup.relIndex M.toAddSubgroup ≤ Ideal.absNorm 𝔞 ^ n := by
  obtain ⟨c, hc, h1⟩ := h1
  obtain ⟨d, hd, h2⟩ := h2
  have hb' : LinearIndependent (𝓞 L) b := hb.restrict_scalars' (𝓞 L)
  set θ : (Fin n → 𝓞 L) →ₗ[𝓞 L] V := Fintype.linearCombination (𝓞 L) b with hθ
  have hθi : Function.Injective θ := hb'.fintypeLinearCombination_injective
  have hθr : LinearMap.range θ = Submodule.span (𝓞 L) (Set.range b) := Fintype.range_linearCombination _ _
  set μ : V →ₗ[𝓞 L] V := c • LinearMap.id with hμ
  have hμi : Function.Injective μ := smul_injective (L := L) hc
  set E := (M.map μ).comap θ with hE
  have hmap : E.map θ = M.map μ := by
    rw [hE, Submodule.map_comap_eq, hθr, inf_eq_right]
    rintro _ ⟨x, hx, rfl⟩
    exact h1 x hx
  have hmap2 : (𝔞 • E).map θ = (𝔞 • M).map μ := by
    rw [Submodule.map_smul'', Submodule.map_smul'', hmap]
  have hEd : ∀ x, (c * d) • x ∈ E := by
    intro x
    refine ⟨d • θ x, h2 _ (hθr ▸ ⟨x, rfl⟩), ?_⟩
    rw [map_smul θ, mul_smul]
    rfl
  have h := relIndex_smul_free 𝔞 h𝔞 E (c * d) (mul_ne_zero hc hd) hEd
  have e1 := AddSubgroup.relIndex_map_map_of_injective (f := θ.toAddMonoidHom) (𝔞 • E).toAddSubgroup
    E.toAddSubgroup hθi
  have e2 := AddSubgroup.relIndex_map_map_of_injective (f := μ.toAddMonoidHom) (𝔞 • M).toAddSubgroup
    M.toAddSubgroup hμi
  have e3 : ((𝔞 • E).map θ).toAddSubgroup.relIndex (E.map θ).toAddSubgroup =
      ((𝔞 • M).map μ).toAddSubgroup.relIndex (M.map μ).toAddSubgroup := by rw [hmap, hmap2]
  have e4 : (𝔞 • E).toAddSubgroup.relIndex E.toAddSubgroup =
      (𝔞 • M).toAddSubgroup.relIndex M.toAddSubgroup := e1.symm.trans (e3.trans e2)
  rwa [e4] at h
end LevelTowerAlt
