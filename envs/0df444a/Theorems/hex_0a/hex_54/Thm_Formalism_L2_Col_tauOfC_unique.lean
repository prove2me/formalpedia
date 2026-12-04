-- Prove2me | Theorems.hex_0a.hex_54.Thm_Formalism_L2_Col_tauOfC_unique
-- name    : Formalism.L2.Col.tauOfC_unique
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:19:29.520224+00:00
-- url     : https://prove2.me/theorems/0a54af2e-8cda-5564-9d9b-3c2f194ab76e
-- title:
--   Col: tau Of C unique
-- statement:
--   The Col construction uses the tau Of C unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedS.lean#L232-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedS.lean#L232-L235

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
variable [Nonempty X.Tau]

theorem Formalism.L2.Col.tauOfC_unique (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K))
    (hw : (Pr.T u : 𝓞 X.K) ∈ w.asIdeal) (P : {P // P ∈ Pr.vT u}) {τ : X.Tau} (h : SeesP w τ P.1 ∨ SeesPbar w τ P.1) :
    tauOfC w P.1 = τ := by sorry
