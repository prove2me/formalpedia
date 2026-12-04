-- Prove2me | solution 1 for GlobalTheory.Mass.TotalMass.real_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:21:02.701708+00:00
-- url     : https://prove2.me/submissions/2b95a349-b2dd-4b0d-97ac-a765d792a7a1

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FewOrbitsSubspacesHermitianLatticeDiscriminant
import Definitions.hex_9f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassIntegralLatticesDiscriminantOrderLe
import Definitions.hex_ef.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TotalMassLatticesOrbitsSubspacesSharpExponent
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.TotalMass
namespace GlobalTheory.Mass.TotalMass
theorem _root_.solution (d i j : ℕ) (L c : ℝ) (hd : d ≠ 0) (hi : i ≠ 0) :
    (i : ℝ) ^ ((j : ℝ) + L) * (c * ((d ^ 2 : ℕ) : ℝ) ^ ((j : ℝ) / 2)) =
      c * ((d * i : ℕ) : ℝ) ^ j * ((d * i : ℕ) : ℝ) ^ L / (d : ℝ) ^ L := by
  have hd' : (0 : ℝ) < d := by positivity
  have hi' : (0 : ℝ) < i := by positivity
  have e : ((d ^ 2 : ℕ) : ℝ) ^ ((j : ℝ) / 2) = (d : ℝ) ^ j := by
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd'.le, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hdL : (0 : ℝ) < (d : ℝ) ^ L := by positivity
  rw [e, Real.rpow_add hi', Real.rpow_natCast]
  push_cast
  rw [Real.mul_rpow hd'.le hi'.le]
  field_simp
  ring
end GlobalTheory.Mass.TotalMass
