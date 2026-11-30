-- Prove2me | solution 2 for GlobalTheory.SteinitzOrder.conj_lam
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T10:45:55.201828+00:00
-- url     : https://prove2.me/submissions/92046d54-fea8-4458-8a19-901e47711c5c

import Mathlib
import Definitions.hex_d3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableRisingS
import Definitions.hex_57.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIntegersOfMemHatO
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_9e.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicCompactDensity_ExistsNatLocal
import Definitions.hex_f5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderLatticeEqSteinitzFormCm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SteinitzOrder
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E]
local notation "𝔽" => maximalRealSubfield E
local notation "cc" => IsCMField.complexConj E

theorem solution (θ x : E) : cc (lam θ x) = lam θ x := by
  unfold lam
  rw [map_div₀, map_sub, map_sub, IsCMField.complexConj_apply_apply, IsCMField.complexConj_apply_apply]
  rw [← neg_sub x, ← neg_sub θ, neg_div_neg_eq]

