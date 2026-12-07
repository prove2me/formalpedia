-- Prove2me | Theorems.hex_18.hex_1b.Thm_GlobalTheory_BKGal_JumpDR_Horiz_Ezpow_mul_mem
-- name    : GlobalTheory.BKGal.JumpDR.Horiz.Ezpow_mul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:19:58.410369+00:00
-- url     : https://prove2.me/theorems/181b9770-7dea-566f-8368-7d1d8e7e2b18
-- title:
--   Horiz: Ezpow mul mem
-- statement:
--   The Horiz construction uses the Ezpow mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsHorizontalVectorOfBreuilKisinJump.lean#L230-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsHorizontalVectorOfBreuilKisinJump.lean#L230-L248

import Mathlib
import Definitions.hex_37.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EzpowMulEzpowNeg
import Definitions.hex_33.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHorizontalVectorOfBreuilKisinJump
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_77.hex_e7.Thm_GlobalTheory_BK_Rot_invL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Matrix GlobalTheory.BK GlobalTheory.BKGal.JumpDR
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpDR GlobalTheory.BKGal.JumpDR.Horiz
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [CompleteSpace K]
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.BKGal.JumpDR.Horiz.Ezpow_mul_mem {j : ℤ} {N : ℕ} (hN : 0 ≤ j + N) {f : K⟦X⟧} (hf : f ∈ invE l e (invL l (A O K)))
    {x : Ahat O K l e} (hx : algebraMap _ (AhatE O K l e) (Ehat O K l e ^ (j + N).toNat * x) =
      algebraMap _ _ (Ehat O K l e ^ N) * hat O l e f) :
    Ezpow K l e (-j) * f ∈ invL l (A O K) := by sorry
