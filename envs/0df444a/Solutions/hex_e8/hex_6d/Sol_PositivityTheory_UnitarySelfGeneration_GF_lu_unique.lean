-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.GF.lu_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:37:51.351213+00:00
-- url     : https://prove2.me/submissions/0ed0530e-997b-42f8-9fe6-56aefb386f15

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_b7.hex_e9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LGenflagLU
import Theorems.hex_77.hex_58.Thm_PositivityTheory_UnitarySelfGeneration_GF_Up_mul
import Theorems.hex_51.hex_ad.Thm_PositivityTheory_UnitarySelfGeneration_GF_Up_inv
import Theorems.hex_20.hex_56.Thm_PositivityTheory_UnitarySelfGeneration_GF_dets_of_lu
import Theorems.hex_aa.hex_d2.Thm_PositivityTheory_UnitarySelfGeneration_GF_uni_mul_up

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar Matrix
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.GF
variable {r : ℕ}
variable {F F' : Type} [Field F] [Field F']
namespace PositivityTheory.UnitarySelfGeneration.GF
theorem _root_.solution {A C C' : Matrix (Fin r) (Fin r) F} (hC : Up C) (h : Uni (A * C)) (hC' : Up C')
    (h' : Uni (A * C')) : A * C = A * C' := by
  have h0 := (dets_of_lu hC h).2.1
  have e : A * C' = A * C * (C⁻¹ * C') := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc C, mul_nonsing_inv _ (IsUnit.mk0 _ h0), Matrix.one_mul]
  have := uni_mul_up h ((hC.inv h0).mul hC') (e ▸ h')
  rw [e, this, Matrix.mul_one]
end PositivityTheory.UnitarySelfGeneration.GF
