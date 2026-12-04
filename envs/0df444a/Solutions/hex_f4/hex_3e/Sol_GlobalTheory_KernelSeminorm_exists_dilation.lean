-- Prove2me | solution 1 for GlobalTheory.KernelSeminorm.exists_dilation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:41:54.78099+00:00
-- url     : https://prove2.me/submissions/cd65c4e2-1051-4d2b-a2ad-834c0a959463

import Mathlib
import Definitions.hex_03.hex_8a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaKernelGrowth
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralCompactLe
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_b2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGrowthOfThetaSquareIntegrable
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_55.hex_cc.Thm_GlobalTheory_AdelicMatrixLattice_lattice
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open scoped Topology Pointwise ENNReal NNReal TensorProduct
open GlobalTheory GlobalTheory.KernelSeminorm
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis GlobalTheory.ThetaGrowth GlobalTheory.Grow GlobalTheory.Size
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {μ : Measure (WO S T)} {𝓕 : Set (WO S T)}
namespace GlobalTheory.KernelSeminorm
theorem _root_.solution {n : ℕ} (hn : 0 < n) :
    ∃ e : WA T S ≃ₜ+ WA T S, (∀ x, e x = n • x) ∧ ∀ x, e x ∈ ratL T S ↔ x ∈ ratL T S := by
  obtain ⟨i1, -⟩ := GlobalTheory.AdelicMatrixLattice.lattice D T S
  have : IsModuleTopology (AF D.host.F) (Formalism.L2.Theta.AE D) := ⟨rfl⟩
  have : IsTopologicalRing (Formalism.L2.Theta.AE D) := IsModuleTopology.isTopologicalRing (AF D.host.F) _
  have hn' : (n : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h1 : incA D (n : D.host.E)⁻¹ * (n : Formalism.L2.Theta.AE D) = 1 := by
    rw [← map_natCast (incA D), ← map_mul, inv_mul_cancel₀ hn', map_one]
  have hl : ∀ x : WA T S, (n • x).map (incA D (n : D.host.E)⁻¹ * ·) = x := fun x => by
    ext i j
    change incA D (n : D.host.E)⁻¹ * (n • x i j) = _
    rw [nsmul_eq_mul, ← mul_assoc, h1, one_mul]
  refine ⟨{ toFun := fun x => n • x
            invFun := fun x => x.map (incA D (n : D.host.E)⁻¹ * ·)
            left_inv := hl
            right_inv := fun x => ?_
            map_add' := fun x y => nsmul_add x y n
            continuous_toFun := continuous_nsmul n
            continuous_invFun := continuous_id.matrix_map (continuous_const.mul continuous_id) }, fun _ => rfl,
    fun x => ⟨?_, fun h => nsmul_mem h n⟩⟩
  · ext i j
    change n • (incA D (n : D.host.E)⁻¹ * x i j) = _
    rw [nsmul_eq_mul, ← mul_assoc, mul_comm (n : Formalism.L2.Theta.AE D), h1, one_mul]
  · rintro ⟨γ, hγ⟩
    refine ⟨γ.map ((n : D.host.E)⁻¹ * ·), ?_⟩
    rw [← hl x]
    ext i j
    exact (map_mul (incA D) _ _).trans (congrArg (incA D (n : D.host.E)⁻¹ * ·) (congrFun (congrFun hγ i) j))
end GlobalTheory.KernelSeminorm
