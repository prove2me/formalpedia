-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.HFlag.exists_forms_eq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T00:41:37.14812+00:00
-- url     : https://prove2.me/submissions/62d49e43-3312-471f-81ea-7c8fa53749ba

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle
import Definitions.hex_44.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeVectorBundlePullbackStatement
import Definitions.hex_db.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtNoetherianModelNoetherianStatement
import Definitions.hex_9e.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalCptIffNormalSchemeStatement
import Definitions.hex_ac.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompatStatement
import Definitions.hex_97.hex_02.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateWeilPullbackStatement
import Definitions.hex_6e.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeConstantRankStatement
import Definitions.hex_b7.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveRootHodgeCptStatement
import Definitions.hex_64.hex_71.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompFieldExtension
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HFlag
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω' V']
theorem _root_.solution {n : ℕ} {b : Fin n → Module.Dual Ω V} (hb : LinearIndependent Ω b) (l : Fin n) :
    ∃ u : V, ∀ k, b k u = if k = l then 1 else 0 := by
  let T : V →ₗ[Ω] (Fin n → Ω) := LinearMap.pi b
  have hT : Function.Surjective T := by
    rw [← LinearMap.dualMap_injective_iff, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    have hc : ∀ k, g (Pi.single k 1) = 0 := by
      have key := linearIndependent_iff'.mp hb Finset.univ (fun k => g (Pi.single k 1)) (by
        ext v
        have h1 := LinearMap.congr_fun hg v
        simp only [LinearMap.dualMap_apply, LinearMap.zero_apply] at h1
        have hv : T v = ∑ k, b k v • (Pi.single k 1 : Fin n → Ω) := by
          ext j; simp [T, Pi.single_apply]
        rw [hv, map_sum] at h1
        simpa [map_smul, _root_.mul_comm] using h1)
      exact fun k => key k (Finset.mem_univ k)
    apply LinearMap.pi_ext
    intro i x
    have : (Pi.single i x : Fin n → Ω) = x • Pi.single i 1 := by
      ext j; simp [Pi.single_apply]
    rw [this, map_smul, hc, smul_zero]
    simp
  obtain ⟨u, hu⟩ := hT (Pi.single l 1)
  exact ⟨u, fun k => by have := congrFun hu k; simpa [T, Pi.single_apply] using this⟩
