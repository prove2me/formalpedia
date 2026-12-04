-- Prove2me | Theorems.hex_21.hex_46.Thm_Formalism_L2_Col_eq_of_pullW_eq
-- name    : Formalism.L2.Col.eq_of_pullW_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:26:27.778882+00:00
-- url     : https://prove2.me/theorems/214617d7-e325-5f7a-b0bf-fee5709275be
-- title:
--   Col: eq of pull W eq
-- statement:
--   The Col construction uses the eq of pull W eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedS.lean#L118-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedS.lean#L118-L127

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

theorem Formalism.L2.Col.eq_of_pullW_eq (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K)) {τ τ' : X.Tau}
    (h : pullW τ w = pullW τ' w) (hP : pullW τ w ∈ Pr.vT u) : τ = τ' := by sorry
