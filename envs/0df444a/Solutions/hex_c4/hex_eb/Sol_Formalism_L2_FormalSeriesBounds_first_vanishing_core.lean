-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.first_vanishing_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:01:37.388311+00:00
-- url     : https://prove2.me/submissions/e93343e4-879f-4e4e-9915-82cf18bf1f78

import Definitions.hex_29.hex_74.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffLMulCvFrob
import Definitions.hex_67.hex_c3.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingAt
import Definitions.hex_3f.hex_0d.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingCore
import Theorems.hex_62.hex_ef.Thm_Formalism_L2_FormalSeriesBounds_LogarithmSeriesLinearTerm_coeff1_of_lgLin
import Theorems.hex_ca.hex_24.Thm_Formalism_L2_FormalSeriesBounds_LogarithmSeriesLinearTerm_coeff_l_mulCv_core
import Theorems.hex_9b.hex_6a.Thm_Formalism_L2_FormalSeriesBounds_FirstVanishing_coeff_l_mulCv_frob
import Theorems.hex_03.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_GmExArith_mm_sub
import Theorems.hex_2d.hex_0d.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_sub
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution : FirstVanishingCore := by
  intro C _ _ V O _ _ dd Y γ U hγ hL k
  have hB := LogarithmSeriesLinearTerm.coeff_l_mulCv_core Y hγ hL k
  have hA := FirstVanishing.coeff_l_mulCv_frob Y hγ k
  simp only [LogarithmSeriesLinearTerm.coeff1_of_lgLin Y hγ hL] at hA
  have h := MaximalIdealCongruence.mm_sub hB hA
  rwa [sub_sub_cancel] at h
end Formalism.L2.FormalSeriesBounds
