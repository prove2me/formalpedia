-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LFTor.rpow_torus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:10:06.212275+00:00
-- url     : https://prove2.me/submissions/28a95a20-71df-4e90-9786-d1a15b088820

import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_6e.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalTorusReduction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFTor
open Ad3 Ad3.LFS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.LFTor
theorem _root_.solution {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a * b) ^ (1 / 2 : ℝ) * (a ^ (1 / 4 : ℝ) * b ^ (-(1 / 2) : ℝ)) = a ^ (3 / 4 : ℝ) := by
  rw [Real.mul_rpow ha.le hb.le, Real.rpow_neg hb.le]
  have hb' : b ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have : a ^ (3 / 4 : ℝ) = a ^ (1 / 2 : ℝ) * a ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add ha]
    norm_num
  rw [this]
  field_simp
end GlobalTheory.CompanionTheory.LFTor
