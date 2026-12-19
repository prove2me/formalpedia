-- Prove2me | Theorems.hex_17.hex_90.Thm_UpperTheory_Esk_HeckeRepresentationSatake_sign_eq
-- name    : UpperTheory.Esk.HeckeRepresentationSatake.sign_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T15:15:58.019006+00:00
-- url     : https://prove2.me/theorems/1790fb06-2fc1-5543-b47f-6257b39cb922
-- title:
--   Hecke Representation Satake: sign eq
-- statement:
--   The Hecke Representation Satake construction uses the sign eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfHRep.lean#L354-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfHRep.lean#L354-L357

import Definitions.hex_06.hex_c6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IsHolVOf
import Definitions.hex_4f.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_HolCap
import Definitions.hex_ed.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_UopSum
import Definitions.hex_f4.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RDual2
import Definitions.hex_43.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_SatR
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_39.hex_a2.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfHRep
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_19.hex_35.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_sign_eq
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_b1.hex_ea.Thm_GlobalTheory_GalThetaSign_sign_eq
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_b7.hex_b7.Thm_GlobalTheory_Published_DeRhamPotSemistable_pi
import Theorems.hex_96.hex_1d.Thm_GlobalTheory_SignedHC_IsRegular_sign_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual Polynomial UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd Matrix
open GlobalTheory.CuspRep (SmIrr Af invT finId pFin locGL finGL GA chiDet)
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HeckeRepresentationSatake

theorem UpperTheory.Esk.HeckeRepresentationSatake.sign_eq (k m : ℕ) : Complex.exp (Complex.I * ((k + 2 * m : ℕ) : ℂ) * Real.pi) = Complex.exp (Complex.I * (k : ℂ) * Real.pi) := by sorry
