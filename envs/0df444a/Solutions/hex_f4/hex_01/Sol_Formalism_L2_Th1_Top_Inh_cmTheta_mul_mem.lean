-- Prove2me | solution 1 for Formalism.L2.Th1.Top.Inh.cmTheta_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:07:09.091066+00:00
-- url     : https://prove2.me/submissions/f804d5b3-a2c0-417f-ba4a-c472fb6d8450

import Definitions.hex_a3.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_UniformGaussModelConditionEquivalent
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_70.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_Th0CharMulOpUTh0HalfPeriodEq
import Definitions.hex_73.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_StdDataCmProof
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_d3.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_FourthPowerStandardLattice
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_0b.hex_b4.Thm_Formalism_L2_Th1_F_cmPairHasCMBy
import Theorems.hex_58.hex_e2.Thm_Formalism_L2_Th1_F_hasCMByScale
import Theorems.hex_09.hex_a6.Thm_Formalism_L2_Th1_H_CmData_odd_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.Inh
open Formalism.L2.Th1.D
open Formalism.L2.Th1.Top
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom IsSelfDual)
namespace Formalism.L2.Th1.Top.Inh
theorem _root_.solution (a₀ : ℕ) (b₀ c₀ : ℤ) (dK : ℕ) (ha : 0 < a₀) (hdK : 0 < dK) (lam : ℂ) (hlam : lam ≠ 0)
    (hok : CmOK a₀ b₀ c₀ dK) (ω : ℂ) (hω : ω ∈ (cmL a₀ b₀ dK ha hdK lam hlam).lattice) :
    Formalism.L2.Th1.F.cmTheta b₀ dK * ω ∈ (cmL a₀ b₀ dK ha hdK lam hlam).lattice := by
  have hb : Odd b₀ := Formalism.L2.Th1.H.CmData.odd_b a₀ b₀ c₀ dK hok.1 hok.2.2.1
  have hcm : Formalism.L2.Th1.CM.HasCMBy dK (cmL a₀ b₀ dK ha hdK lam hlam) :=
    Formalism.L2.Th1.F.hasCMByScale dK _ lam hlam (Formalism.L2.Th1.F.cmPairHasCMBy a₀ b₀ c₀ dK ha hdK hok.1 hb)
  obtain ⟨k, hk⟩ := hb
  have hθ : Formalism.L2.Th1.F.cmTheta b₀ dK = (k : ℂ) + Formalism.L2.Th1.CM.omegaK dK := by
    unfold Formalism.L2.Th1.F.cmTheta Formalism.L2.Th1.CM.omegaK
    rw [hk]
    push_cast
    ring
  rw [hθ, add_mul]
  refine Submodule.add_mem _ ?_ (hcm ω hω)
  have : (k : ℂ) * ω = k • ω := by rw [zsmul_eq_mul]
  rw [this]
  exact Submodule.smul_of_tower_mem _ k hω
end Formalism.L2.Th1.Top.Inh
