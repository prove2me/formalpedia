-- Prove2me | Theorems.hex_21.hex_b1.Thm_Formalism_HC_AnyGrp_o_eq_level
-- name    : Formalism.HC.AnyGrp.o_eq_level
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:28:09.740121+00:00
-- url     : https://prove2.me/theorems/21b189f2-22a0-5ed0-bae4-86d52d4b03f8
-- title:
--   Any Grp: o eq level
-- statement:
--   The Any Grp construction uses the o eq level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/InertiaGaloisSymmetry/AnyLevel.lean#L203-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/InertiaGaloisSymmetry/AnyLevel.lean#L203-L205

import Definitions.hex_68.hex_7d.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_OfCharLevel
import Definitions.hex_c6.hex_2c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_AnyFrame
import Definitions.hex_43.hex_e6.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_AnyLevel
import Theorems.hex_51.hex_ee.Thm_Formalism_HC_CharData_exists_sqq
import Theorems.hex_0f.hex_c3.Thm_Formalism_HC_CharData_muPM
import Theorems.hex_33.hex_0f.Thm_Formalism_HC_EvenData_exact
import Theorems.hex_af.hex_bd.Thm_Formalism_HC_EvenData_exists_sqq
import Theorems.hex_b6.hex_43.Thm_Formalism_HC_EvenData_frame_e
import Theorems.hex_51.hex_34.Thm_Formalism_HC_EvenData_host_QS
import Theorems.hex_f7.hex_35.Thm_Formalism_HC_EvenData_host_d
import Theorems.hex_e4.hex_c7.Thm_Formalism_HC_EvenData_host_q
import Theorems.hex_93.hex_2a.Thm_Formalism_HC_EvenData_muPM
import Theorems.hex_52.hex_3d.Thm_Formalism_HC_EvenData_o_eq
import Theorems.hex_08.hex_07.Thm_Formalism_HC_EvenData_psQ
import Theorems.hex_b1.hex_88.Thm_Formalism_HC_EvenData_twoGroup
import Theorems.hex_e6.hex_55.Thm_Formalism_HC_EvenGrp_QS_le
import Theorems.hex_19.hex_0e.Thm_Formalism_HC_EvenGrp_coprimeFifteen_of_coprime
import Theorems.hex_bf.hex_b6.Thm_Formalism_HC_EvenGrp_exact
import Theorems.hex_ed.hex_31.Thm_Formalism_HC_EvenGrp_exact_data
import Theorems.hex_7a.hex_e3.Thm_Formalism_HC_EvenGrp_exceptional_character_condition
import Theorems.hex_33.hex_b7.Thm_Formalism_HC_EvenGrp_exists_sqq
import Theorems.hex_6d.hex_b3.Thm_Formalism_HC_EvenGrp_frame_e
import Theorems.hex_3f.hex_ef.Thm_Formalism_HC_EvenGrp_host_QS
import Theorems.hex_e3.hex_f9.Thm_Formalism_HC_EvenGrp_host_d
import Theorems.hex_74.hex_43.Thm_Formalism_HC_EvenGrp_host_q
import Theorems.hex_0f.hex_4a.Thm_Formalism_HC_EvenGrp_keptInXp
import Theorems.hex_8e.hex_2c.Thm_Formalism_HC_EvenGrp_muPM
import Theorems.hex_97.hex_0b.Thm_Formalism_HC_EvenGrp_o_eq
import Theorems.hex_e3.hex_3a.Thm_Formalism_HC_EvenGrp_o_eq_level
import Theorems.hex_30.hex_5f.Thm_Formalism_HC_EvenGrp_prim_theta
import Theorems.hex_f4.hex_fb.Thm_Formalism_HC_EvenGrp_psQ
import Theorems.hex_c5.hex_b6.Thm_Formalism_HC_EvenGrp_theta_mem
import Theorems.hex_e6.hex_c2.Thm_Formalism_HC_EvenGrp_twoGroup
import Theorems.hex_bc.hex_b4.Thm_Formalism_HC_ModData_exact
import Theorems.hex_b1.hex_2d.Thm_Formalism_HC_ModData_exists_sqq
import Theorems.hex_ca.hex_24.Thm_Formalism_HC_ModData_frame_e
import Theorems.hex_f1.hex_f4.Thm_Formalism_HC_ModData_host_QS
import Theorems.hex_11.hex_e8.Thm_Formalism_HC_ModData_host_d
import Theorems.hex_83.hex_f2.Thm_Formalism_HC_ModData_host_q
import Theorems.hex_21.hex_36.Thm_Formalism_HC_ModData_muPM
import Theorems.hex_48.hex_54.Thm_Formalism_HC_ModData_o_eq
import Theorems.hex_bb.hex_df.Thm_Formalism_HC_ModData_psQ
import Theorems.hex_41.hex_c6.Thm_Formalism_HC_ModData_twoGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.HC
open Formalism.FrobeniusOrbits
open Formalism.HC.AnyGrp
open EvenGrp hiding data frame frame_e o_eq twoGroup QS_le exact_data theta theta_mem host host_q host_d host_QS psQ exact muPM
  coprimeFifteen_of_coprime exists_sqq prim_theta keptInXp exceptional_character_condition o_eq_level
variable {M : ℕ} [NeZero M] (Ξ : Subgroup (DirichletCharacter ℂ M)) (e : ℕ)
variable {q d : ℕ} (hH : HostHyp q d) (hc : Nat.Coprime M (q * d)) (he : 2 ≤ e)
  (hs : ∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ M → jacobiSym (-(d : ℤ)) l = 1)

theorem Formalism.HC.AnyGrp.o_eq_level : (frame Ξ e).o = (Level.ofSub Ξ).o := by sorry
