-- Prove2me | solution 1 for GlobalTheory.HalfBComp.halfB_mem_locP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T13:01:34.099298+00:00
-- url     : https://prove2.me/submissions/80f21a51-cbe4-4d81-8a21-dcf371b12f07

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmAtSmulRight
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_40.hex_28.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_DifferentiableOfChar
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_2e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSupportInDivLattice
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_8c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergOperatorFinitePartLatticeVacuumSign
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignFirst
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_f8.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StdCharSymplecticHalfPeriodLatticeEqOne
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulIntMemLatO
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_40.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjPrincipalFractionalIntegralIdempotentSum
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_c4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmVacuumEqSplitFacSmulSum
import Definitions.hex_d9.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsDenominatorAvoidingGivenPrimesStatement
import Definitions.hex_78.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OffIdempotentMemIdealTwoIntegersStatement
import Definitions.hex_5b.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HalfBComponentsMemCompletedLatticeOffConj
import Theorems.hex_30.hex_dc.Thm_Formalism_FourierDecayAlt_P_B4_cast_ne_zero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HalfBComp
open GlobalTheory.AdForm.HalfPairing GlobalTheory.LatVac
namespace GlobalTheory.HalfBComp
theorem _root_.solution {E : Type} [Field E] [NumberField E] [StarRing E] {a b : ℕ}
    {SS : Finset (HeightOneSpectrum (𝓞 E))} {M : Submodule (𝓞 E) (Formalism.L2.Col.HomE E a b)} {c : ℕ} (hc : 0 < c)
    {y : Formalism.L2.Col.HomE E a b} (hy : y ∈ halfBO SS M c) {P : HeightOneSpectrum (𝓞 E)} (hP : P ∈ SS) :
    y ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal M := by
  have h : ((c : E) ^ expS SS P)⁻¹ • y ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal M := (Submodule.mem_iInf _).1 hy P
  have he : expS SS P = 1 := by
    unfold expS; rw [if_pos hP]
  have hc' : (c : E) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  rw [he, zpow_one] at h
  have := nsmul_mem h c
  rwa [← Nat.cast_smul_eq_nsmul E, smul_smul, mul_inv_cancel₀ hc', one_smul] at this
end GlobalTheory.HalfBComp
