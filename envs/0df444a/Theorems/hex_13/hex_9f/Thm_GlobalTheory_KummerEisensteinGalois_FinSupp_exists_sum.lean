-- Prove2me | Theorems.hex_13.hex_9f.Thm_GlobalTheory_KummerEisensteinGalois_FinSupp_exists_sum
-- name    : GlobalTheory.KummerEisensteinGalois.FinSupp.exists_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T16:26:14.468439+00:00
-- url     : https://prove2.me/theorems/139fe5c0-5a8d-59be-8f8b-fe6285db00f5
-- title:
--   Fin Supp: exists sum
-- statement:
--   The Fin Supp construction uses the exists sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsLamOfLSmulIff.lean#L98-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsLamOfLSmulIff.lean#L98-L106

import Mathlib
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_2a.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AdmissibleTwistIffAdmissibleUntwisted
import Definitions.hex_3b.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_KumValUnique
import Definitions.hex_d2.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamOfLSmulIff
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_60.hex_e0.Thm_GlobalTheory_CM_LatModel_exists_sum
import Theorems.hex_57.hex_a1.Thm_GlobalTheory_ChooseForms_single
import Theorems.hex_07.hex_e5.Thm_GlobalTheory_Ex_StepInh_exists_sum
import Theorems.hex_b0.hex_0c.Thm_GlobalTheory_FieldBaseChange_IsExtension_exists_sum
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_69.hex_ec.Thm_GlobalTheory_LocTriv_exists_sum
import Theorems.hex_fc.hex_43.Thm_GlobalTheory_MemLoc_LogEx_exists_sum
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_e7.hex_49.Thm_GlobalTheory_NewPrime_IsChar_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_ba.hex_d1.Thm_GlobalTheory_SectionsProduct_exists_sum
import Theorems.hex_4b.hex_95.Thm_GlobalTheory_UU_BoxSec_exists_sum
import Theorems.hex_34.hex_96.Thm_GlobalTheory_WeierstrassCurve_exists_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open GlobalTheory.KZ GlobalTheory.Glue
open GlobalTheory GlobalTheory.KummerEisensteinGalois
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.KummerEisensteinGalois.FinSupp.exists_sum {lam : (ℕ → Qbar l) →ₗ[Qbar l] Qbar l} (h : FinSupp lam) :
    ∃ S : Finset ℕ, ∀ f : ℕ → Qbar l, lam f = ∑ s ∈ S, lam (Pi.single s 1) * f s := by sorry
