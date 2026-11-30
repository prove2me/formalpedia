-- Prove2me | Theorems.hex_3a.hex_a1.Thm_ReciprocityTheory_AnForm_A_mdisc_conjTranspose_mul_mul
-- name    : ReciprocityTheory.AnForm.A.mdisc_conjTranspose_mul_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T14:00:48.041583+00:00
-- url     : https://prove2.me/theorems/3aa1e282-a969-5f46-90f0-d301d2fabeb1
-- title:
--   A: mdisc conj Transpose mul mul
-- statement:
--   The A construction uses the mdisc conj Transpose mul mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PlurisubharmonicFunctions/MdiscSt.lean#L237-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PlurisubharmonicFunctions/MdiscSt.lean#L237-L243

import Definitions.hex_bd.hex_dd.Def_ReciprocityTheory_AnalyticForms_MaIntEmpty
import Definitions.hex_bf.hex_3c.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscPos
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open Matrix
open scoped ComplexOrder
variable {D : ℕ}

theorem ReciprocityTheory.AnForm.A.mdisc_conjTranspose_mul_mul (P : Matrix (Fin D) (Fin D) ℂ)
    (A : Fin D → Matrix (Fin D) (Fin D) ℂ) :
    mdisc (fun k => Pᴴ * A k * P) = (Complex.normSq P.det : ℂ) * mdisc A := by sorry
