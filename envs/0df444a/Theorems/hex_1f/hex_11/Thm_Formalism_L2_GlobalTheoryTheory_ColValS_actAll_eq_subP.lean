-- Prove2me | Theorems.hex_1f.hex_11.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_actAll_eq_subP
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.actAll_eq_subP
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T18:11:09.382506+00:00
-- url     : https://prove2.me/theorems/1f11f447-5ce1-5b52-82b8-923d08884bf0
-- title:
--   Col Val S: act All eq sub P
-- statement:
--   The Col Val S construction uses the act All eq sub P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/NfAllSmulSelfRe.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/NfAllSmulSelfRe.lean#L44-L46

import Definitions.hex_03.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_MemIffOfLocBasisG
import Definitions.hex_23.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColInf
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_56.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_NfAllSmulSelfRe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.ColValS.actAll_eq_subP (lam : ι → DomWeight n) (Z : ι → Matrix (Fin n) (Fin n) ℂ)
    (p : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    Formalism.MainNotions.flipTwoThree.actAll lam Z p = (∏ τ, (Z τ).det ^ (lam τ).detShift) • Formalism.L2.Forms.subP (fun τ => (Z τ)ᵀ) p := by sorry
