-- Prove2me | Theorems.hex_42.hex_b4.Thm_GlobalTheory_LatJet_An_HolLiftProof_holLift_std
-- name    : GlobalTheory.LatJet.An.HolLiftProof.holLift_std
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:39:16.951385+00:00
-- url     : https://prove2.me/theorems/42b40bcf-be30-5384-b8d2-c4ee05ce8428
-- title:
--   Hol Lift Proof: hol Lift std
-- statement:
--   The Hol Lift Proof construction uses the hol Lift std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitOfPiNeZero.lean#L150-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitOfPiNeZero.lean#L150-L226

import Mathlib
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_69.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasAlgebraicChartsOfIsStandardSmooth
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitOfPiNeZero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatJet.An
open scoped Topology
open GlobalTheory GlobalTheory.LatJet GlobalTheory.LatJet.An GlobalTheory.LatJet.An.HolLiftProof
open GlobalTheory.AffinePoints
variable {I : Type} [Fintype I] {n : ℕ}

theorem GlobalTheory.LatJet.An.HolLiftProof.holLift_std (hC : JetCalc) (B : Type) [CommRing B] [Algebra ℂ B] (d : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension d ℂ B] (J : JetRing ℂ I n) (j : B →ₐ[ℂ] J.B) :
    ∃ (U : Set (I → ℂ)) (y : (I → ℂ) → (B →ₐ[ℂ] ℂ)), IsOpen U ∧ 0 ∈ U ∧
      (∀ b, DifferentiableOn ℂ (fun z ↦ y z b) U) ∧ ∀ b, j b = jet J fun z ↦ y z b := by sorry
