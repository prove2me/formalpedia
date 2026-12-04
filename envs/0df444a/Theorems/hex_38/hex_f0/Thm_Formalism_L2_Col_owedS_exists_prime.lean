-- Prove2me | Theorems.hex_38.hex_f0.Thm_Formalism_L2_Col_owedS_exists_prime
-- name    : Formalism.L2.Col.owedS_exists_prime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:18:41.041708+00:00
-- url     : https://prove2.me/theorems/38f0430e-d1a7-52a7-95be-3f703f762453
-- title:
--   Col: owed S exists prime
-- statement:
--   The Col construction uses the owed S exists prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedS.lean#L322-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedS.lean#L322-L353

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X}

theorem Formalism.L2.Col.owedS_exists_prime (τ : X.Tau) {x : 𝓞 X.E} (hx0 : x ≠ 0) (hx : ¬ IsUnit x) :
    ∃ w : HeightOneSpectrum (𝓞 X.K), X.embO τ x ∈ w.asIdeal := by sorry
