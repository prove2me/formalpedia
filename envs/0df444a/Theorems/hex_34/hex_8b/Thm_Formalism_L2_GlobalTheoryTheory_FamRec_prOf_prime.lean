-- Prove2me | Theorems.hex_34.hex_8b.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_prOf_prime
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.prOf_prime
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T20:45:52.399306+00:00
-- url     : https://prove2.me/theorems/348bfd14-7c3e-59a2-812d-4bd24570576d
-- title:
--   Fam Rec: pr Of prime
-- statement:
--   The Fam Rec construction uses the pr Of prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L47-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L47-L53

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)

theorem Formalism.L2.GlobalTheoryTheory.FamRec.prOf_prime {p : ℕ} (hp : p ∈ prOf L) : p.Prime := by sorry
