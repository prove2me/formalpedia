-- Prove2me | Theorems.hex_05.hex_ac.Thm_GlobalTheory_Mum_FibreReg_regular_quotient
-- name    : GlobalTheory.Mum.FibreReg.regular_quotient
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:00:28.879158+00:00
-- url     : https://prove2.me/theorems/05ac2d30-be7f-512d-8b3f-1433cf9b7034
-- title:
--   Fibre Reg: regular quotient
-- statement:
--   The Fibre Reg construction uses the regular quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralElemNearFibreOfGenericPoint.lean#L30-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralElemNearFibreOfGenericPoint.lean#L30-L45

import Mathlib
import Definitions.hex_c1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValEq
import Definitions.hex_9b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageGenericBaseChangeModificatio
import Definitions.hex_8e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralElementAffineSectionGenerated
import Definitions.hex_e4.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValueIsIntegralOfIntegralAtPoints
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_a2.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralElemNearFibreOfGenericPoint
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.FibreReg
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

theorem GlobalTheory.Mum.FibreReg.regular_quotient (c : B) (p : Ideal A)
    (hc : ∀ b : B, c * b ∈ p.map (algebraMap A B) → b ∈ p.map (algebraMap A B))
    {N : Type} [AddCommGroup N] [Module A N] (e : N ≃ₗ[A] A ⧸ p) :
    ∀ z : B ⊗[A] N, c • z = 0 → z = 0 := by sorry
