-- Prove2me | Theorems.hex_2b.hex_d5.Thm_GlobalTheory_BCT_twOrb_globFn_eq_finprod
-- name    : GlobalTheory.BCT.twOrb_globFn_eq_finprod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T22:20:08.454457+00:00
-- url     : https://prove2.me/theorems/2bd5e235-db05-5a7a-b4b4-abfd2424fb59
-- title:
--   BCT: tw Orb glob Fn eq finprod
-- statement:
--   The BCT construction uses the tw Orb glob Fn eq finprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralProductEqFinprod.lean#L30-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralProductEqFinprod.lean#L30-L140

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_83.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalFinitenessRegularSemisimpleCentralizStatement
import Definitions.hex_aa.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralPropertiesStatement
import Definitions.hex_3e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralRestrictedProductEqProdStatement
import Definitions.hex_fd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicUnitaryPointLocalComponentMemLocalUnStatement
import Definitions.hex_fe.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUnitaryLocalComponentToLocalUnitaryGroStatement
import Definitions.hex_0f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicUnitaryPointEqOfSectionComponentsEqStatement
import Definitions.hex_a3.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryPointOfLocalFamilyStatement
import Definitions.hex_60.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyFiniteAdelicUnitaryComponentMemIntegraStatement
import Definitions.hex_b3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactDefiniteUnitaryRestrictedProductStatement
import Definitions.hex_04.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalComponentDefiniteUnitaryFinitePartEqLocalPoStatement
import Definitions.hex_49.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyDefiniteUnitaryLocalPointMemMaxCompactStatement
import Definitions.hex_29.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralConjugateMemCentralizerMulInteStatement
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentraliserCompactPartLeIntegralAlmostAllStatement
import Definitions.hex_b7.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerLocalUnitaryCommOfSeparableStatement
import Definitions.hex_e4.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteUnitaryLocalPointEqMapRationalStatement
import Definitions.hex_ab.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightStabilizerConjBiinvariantFiniteIndexStatement
import Definitions.hex_d4.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleCosetsMeetingCompactSupportConjStatement
import Definitions.hex_f7.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductEqFinprod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.BCT

theorem GlobalTheory.BCT.twOrb_globFn_eq_finprod : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ n : ℕ, 1 ≤ n → ∀ (S : Set (Pl E)), IsSection S → ∀ (K' : ∀ w : Pl E, Subgroup (UL n w)), IsLevelFam (fun w : Pl E => MonoidHom.id (UL n w)) (KL n) K' → ∀ f : ∀ w : Pl E, UL n w → ℂ, IsTest (KL n) K' f → ∀ γ : UE E n, γ.1.val.charpoly.Separable → twOrb (MonoidHom.id _) (globLev S (KL n)) (finPt γ) (globFn S f) = ∏ᶠ w ∈ S, twOrb (MonoidHom.id _) (KL n w) (locPt w γ) (f w) := by sorry
