-- Prove2me | Theorems.hex_01.hex_db.Thm_UpperTheory_Esk_ModulusCharacterLemmas_norm_eq
-- name    : UpperTheory.Esk.ModulusCharacterLemmas.norm_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T15:04:14.368785+00:00
-- url     : https://prove2.me/theorems/01db3a87-50d2-566b-b1d0-22fd59cd67bb
-- title:
--   Modulus Character Lemmas: norm eq
-- statement:
--   The Modulus Character Lemmas construction uses the norm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfGMod.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfGMod.lean#L25-L27

import Definitions.hex_06.hex_c6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IsHolVOf
import Definitions.hex_78.hex_5e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfGMod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_f4.hex_03.Thm_Formalism_L2_Col_GFamS_Ev_norm_eq
import Theorems.hex_4c.hex_39.Thm_Formalism_L2_Col_GFam_Ev_norm_eq
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_83.hex_7b.Thm_GlobalTheory_BetaAdd_norm_eq
import Theorems.hex_d0.hex_b5.Thm_GlobalTheory_CuspRep_CuspSub_IsUnitary_norm_eq
import Theorems.hex_fd.hex_82.Thm_GlobalTheory_LocM_KF_norm_eq
import Theorems.hex_49.hex_f0.Thm_GlobalTheory_MatchParts_norm_eq
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_3c.hex_87.Thm_GlobalTheory_NormSign_norm_eq
import Theorems.hex_b9.hex_e6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_norm_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Sd UpperTheory.V.Sd.Wc
open scoped NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ModulusCharacterLemmas
variable {F : Type} [Field F] [NumberField F]

theorem UpperTheory.Esk.ModulusCharacterLemmas.norm_eq (w : Pl F) {x : w.adicCompletion F} {m : ℤ} (hm : Valued.v x = WithZero.exp m) :
    ‖x‖ = ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ m := by sorry
