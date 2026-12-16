-- Prove2me | solution 1 for GlobalTheory.TwV.DelA.leftSide_odd
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T19:34:09.474622+00:00
-- url     : https://prove2.me/submissions/f15edb30-71c6-4cbf-ba2c-f8b78df0581e

import Mathlib
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_9b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EvalStdFramesEqDetPowerMulBlockValue
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealPlaceBlockWeightLastEntryConsecutiveLevelsStatement
import Definitions.hex_6a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ModelPartitionSizeExtensionFirstLastRowsStatement
import Definitions.hex_20.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ModelPolynomialOddDegreeOfRealisesFramePolyStatement
import Definitions.hex_51.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SubstitutedValueAtComplexPointOddBlocksStatement
import Definitions.hex_54.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NumeratorDivDenominatorAtComplexPointStatement
import Definitions.hex_81.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OperatorIdentityLeftSideComplexPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelA
theorem _root_.solution (u e d d' e' : ℂ) (n : ℕ) (c s w : ℤ) (hd : d ≠ 0) (hd' : d' ≠ 0) (he : e * e = 1) (he' : e' * e' = 1)
    (hu : u = e' * d'⁻¹) :
    (u ^ ((n : ℤ) - 1) * e * d) ^ ((n : ℤ) * c - s) * (u ^ (c - s) * (u ^ n * e * d) ^ (c - (n : ℤ) * c + s)) * u ^ (w - c) * d ^ (-w)
      = (e * e') ^ w * d' ^ (-w) * (e * d⁻¹) ^ (w - c) := by
  have he0 : e ≠ 0 := left_ne_zero_of_mul_eq_one he
  have he0' : e' ≠ 0 := left_ne_zero_of_mul_eq_one he'
  obtain ⟨E, rfl⟩ : ∃ E : ℂˣ, (E : ℂ) = e := ⟨Units.mk0 e he0, rfl⟩
  obtain ⟨E', rfl⟩ : ∃ E : ℂˣ, (E : ℂ) = e' := ⟨Units.mk0 e' he0', rfl⟩
  obtain ⟨D, rfl⟩ : ∃ E : ℂˣ, (E : ℂ) = d := ⟨Units.mk0 d hd, rfl⟩
  obtain ⟨D', rfl⟩ : ∃ E : ℂˣ, (E : ℂ) = d' := ⟨Units.mk0 d' hd', rfl⟩
  subst hu
  have hE : E * E = 1 := Units.ext (by simpa using he)
  have key : ((E' * D'⁻¹) ^ ((n : ℤ) - 1) * E * D) ^ ((n : ℤ) * c - s) *
      ((E' * D'⁻¹) ^ (c - s) * ((E' * D'⁻¹) ^ n * E * D) ^ (c - (n : ℤ) * c + s)) *
      (E' * D'⁻¹) ^ (w - c) * D ^ (-w)
      = (E * E') ^ w * D' ^ (-w) * (E * D⁻¹) ^ (w - c) := by
    apply Additive.ofMul.injective
    have he2 := congrArg Additive.ofMul hE
    simp only [ofMul_mul, ofMul_inv, ofMul_zpow, ofMul_pow, ofMul_one] at he2 ⊢
    linear_combination (norm := module) (c - w) • he2
  have := congrArg Units.val key
  push_cast at this
  exact this
