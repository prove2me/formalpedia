-- Prove2me | Theorems.hex_2f.hex_20.Thm_Formalism_L2_Ker_xiS_lin_vec
-- name    : Formalism.L2.Ker.xiS_lin_vec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:57:47.471255+00:00
-- url     : https://prove2.me/theorems/2f207708-377b-5961-ab95-a416e8d5fd99
-- title:
--   Ker: xi S lin vec
-- statement:
--   The Ker construction uses the xi S lin vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/AlternatingFormStandardHermitian.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/AlternatingFormStandardHermitian.lean#L31-L34

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.L2.Ker.xiS_lin_vec (H : Sesq V) (α : V → ℂ) (vol : ℝ) (SA SB : Finset V) (a : ℂ) (Φ e e' : V → ℂ) (z : V) :
    xiS H α vol SA SB Φ (fun v => a * e v + e' v) z = a * xiS H α vol SA SB Φ e z + xiS H α vol SA SB Φ e' z := by sorry
