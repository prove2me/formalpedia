-- Prove2me | solution 2 for OAI.Cotype.dualPairing_radProjection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T22:42:26.92383+00:00
-- url     : https://prove2.me/submissions/9a4c5a84-ea43-4d58-9241-a1d1071fae26

-- Generated from openai/math@1581d4c lean/OAI/Analysis/Cotype/KConvexDuality.lean:L40-L53
-- (upload_full_project.md Phase 4): solution for node OAI.Cotype.dualPairing_radProjection. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_92.hex_f0.Def_Cotype
import Definitions.hex_d1.hex_d4.Def_OAI_Analysis_Cotype_ComplexDualLift
import Definitions.hex_84.hex_2c.Def_OAI_Analysis_Cotype_Cube
import Definitions.hex_65.hex_30.Def_OAI_Analysis_Cotype_Target
import Definitions.hex_7d.hex_c6.Def_OAI_Analysis_Cotype_Moments
import Definitions.hex_a7.hex_2c.Def_OAI_Analysis_Cotype_Fourier
import Definitions.hex_0b.hex_cd.Def_OAI_Analysis_Cotype_ScalarWalsh
import Definitions.hex_3f.hex_f6.Def_OAI_Analysis_Cotype_VectorWalsh
import Definitions.hex_13.hex_ae.Def_OAI_Analysis_Cotype_WalshNorm
import Definitions.hex_c4.hex_bc.Def_OAI_Analysis_Cotype_WalshCoordinates
import Definitions.hex_f0.hex_05.Def_OAI_Analysis_Cotype_WalshDuality
import Definitions.hex_e7.hex_e2.Def_OAI_Analysis_Cotype_CubeNoise
import Definitions.hex_55.hex_df.Def_OAI_Analysis_Cotype_ProjectionProducts
import Definitions.hex_ae.hex_d7.Def_OAI_Analysis_Cotype_UniformL1
import Definitions.hex_62.hex_f4.Def_OAI_Analysis_Cotype_BConvexity
import Definitions.hex_88.hex_06.Def_OAI_Analysis_Cotype_ProjectionAverages
import Definitions.hex_aa.hex_cc.Def_OAI_Analysis_Cotype_ProjectionSemigroup
import Definitions.hex_19.hex_f5.Def_OAI_Analysis_Cotype_ProjectionSemigroupBasics
import Definitions.hex_fb.hex_73.Def_OAI_Analysis_Cotype_ProjectionSpectrum
import Definitions.hex_aa.hex_da.Def_OAI_Analysis_Cotype_ComplexProjectionPolynomial
import Definitions.hex_33.hex_9d.Def_OAI_Analysis_Cotype_ComplexProjectionSpectrum
import Definitions.hex_79.hex_9d.Def_OAI_Analysis_Cotype_ProjectionGenerator
import Definitions.hex_04.hex_e9.Def_OAI_Analysis_Cotype_PowerGapInverse
import Definitions.hex_40.hex_b2.Def_OAI_Analysis_Cotype_ExponentialIntegral
import Definitions.hex_65.hex_c5.Def_OAI_Analysis_Cotype_ProjectionResolvent
import Definitions.hex_96.hex_7d.Def_OAI_Analysis_Cotype_SectorResolvent
import Definitions.hex_75.hex_df.Def_OAI_Analysis_Cotype_FiniteContour
import Definitions.hex_d0.hex_f0.Def_OAI_Analysis_Cotype_NoiseHypercontractivity
import Definitions.hex_9d.hex_47.Def_OAI_Analysis_Cotype_QuadraticTypeTensor
import Definitions.hex_63.hex_d3.Def_OAI_Analysis_Cotype_WalshAmplification
import Definitions.hex_df.hex_a7.Def_OAI_Analysis_Cotype_FiniteL2Dual
import Definitions.hex_fc.hex_44.Def_OAI_Analysis_Cotype_DualMomentLifts
import Definitions.hex_96.hex_79.Def_OAI_Analysis_Cotype_FiniteSupDual
import Definitions.hex_fd.hex_c9.Def_OAI_Analysis_Cotype_PrimalMomentLifts
import Definitions.hex_ee.hex_eb.Def_OAI_Analysis_Cotype_CotypeAmplification

-- ---- from OAI.Analysis.Cotype.KConvexDuality ----
namespace OAI

noncomputable section

open scoped BigOperators
open WithLp
namespace Cotype
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem dualPairing_radProjection {n : ℕ} (f : Cube n → X) (g : Cube n → (X →L[ℝ] ℝ)) :
    dualPairing f (radProjection (X →L[ℝ] ℝ) g) = dualPairing (radProjection X f) g := by
  calc
    _ = ∑ i, average (fun ε => sign (ε i) * (moment (X →L[ℝ] ℝ) g i) (f ε)) := by
      simp [dualPairing, radProjection, rademacherSum, average_sum]
    _ = ∑ i, (moment (X →L[ℝ] ℝ) g i) (moment X f i) := by
      apply Finset.sum_congr rfl; intro i hi
      generalize moment (X →L[ℝ] ℝ) g i = φ
      simp [moment, average]
    _ = ∑ i, average (fun η => sign (η i) * g η (moment X f i)) := by
      apply Finset.sum_congr rfl; intro i hi
      generalize moment X f i = x
      simp [moment, average]
    _ = _ := by simp [dualPairing, radProjection, rademacherSum, average_sum]

end Cotype

end

end OAI

-- ---- platform node ----
open OAI OAI.Cotype
open scoped BigOperators
open WithLp


theorem solution : type_of% @_root_.OAI.Cotype.dualPairing_radProjection := @_root_.OAI.Cotype.dualPairing_radProjection
