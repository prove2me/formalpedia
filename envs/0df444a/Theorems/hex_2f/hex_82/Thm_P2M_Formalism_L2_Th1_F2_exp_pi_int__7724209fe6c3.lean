-- Prove2me | Theorems.hex_2f.hex_82.Thm_P2M_Formalism_L2_Th1_F2_exp_pi_int__7724209fe6c3
-- name    : P2M_Formalism_L2_Th1_F2_exp_pi_int__7724209fe6c3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:57:45.62627+00:00
-- url     : https://prove2.me/theorems/2f82c3a2-4008-5558-ad83-8096e20754aa
-- title:
--   P2 M Formalism L2 Th1 F2 exp pi int  7724209fe6c3: P2 M Formalism L2 Th1 F2 exp pi int  7724209fe6c3
-- statement:
--   The P2 M Formalism L2 Th1 F2 exp pi int  7724209fe6c3 construction uses the P2 M Formalism L2 Th1 F2 exp pi int  7724209fe6c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/CmSignEqOneOrNegOne.lean#L125-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/CmSignEqOneOrNegOne.lean#L125-L129

import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_e6.hex_38.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_Th0TranslateProduct
import Definitions.hex_e6.hex_d0.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_CmSignEqOneOrNegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions

theorem P2M_Formalism_L2_Th1_F2_exp_pi_int__7724209fe6c3 (m : ℤ) : Complex.exp ((Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ)) = (-1 : ℂ) ^ m := by sorry

alias «Formalism».«L2».«Th1».«F2».«exp_pi_int'» := P2M_Formalism_L2_Th1_F2_exp_pi_int__7724209fe6c3
