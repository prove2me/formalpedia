-- Prove2me | Theorems.hex_1f.hex_a3.Thm_Formalism_L2_GlobalTheoryTheory_Br_fnOf_trG
-- name    : Formalism.L2.GlobalTheoryTheory.Br.fnOf_trG
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:29:56.216494+00:00
-- url     : https://prove2.me/theorems/1fa31814-1f5e-59f1-942f-21531cd0eb11
-- title:
--   Br: fn Of tr G
-- statement:
--   The Br construction uses the fn Of tr G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NfAllSmulReB.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NfAllSmulReB.lean#L14-L17

import Definitions.hex_69.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExistsOnOfPosDef
import Definitions.hex_56.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_NfAllSmulSelfRe
import Definitions.hex_98.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NfAllSmulReB
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix Formalism.UG
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.Br.fnOf_trG (G : ι → Matrix (Fin n) (Fin n) ℂ) (s : ι → ℤ) (M g : ι → Matrix (Fin n) (Fin n) ℂ)
    (hg : ∀ τ, IsUnit (g τ).det) (P : MvPolynomial (ι × Fin n × Fin n) ℂ) (y : Frames G) :
    fnOf G s M P (y.tr g hg) = fnOf G s (fun τ => M τ * g τ) P y := by sorry
