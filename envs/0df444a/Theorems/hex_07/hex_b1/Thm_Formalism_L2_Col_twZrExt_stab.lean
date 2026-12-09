-- Prove2me | Theorems.hex_07.hex_b1.Thm_Formalism_L2_Col_twZrExt_stab
-- name    : Formalism.L2.Col.twZrExt_stab
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T00:06:10.165951+00:00
-- url     : https://prove2.me/theorems/07b14faa-8415-59dd-b5ad-537d657ffd59
-- title:
--   Col: tw Zr Ext stab
-- statement:
--   The Col construction uses the tw Zr Ext stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwZero.lean#L110-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwZero.lean#L110-L131

import Definitions.hex_9e.hex_51.Def_Formalism_LocalToGlobal_Columns_ChainTwMain
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalToGlobal_Columns_ChainTwZero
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n c : ℕ}

theorem Formalism.L2.Col.twZrExt_stab (P : HeightOneSpectrum (𝓞 E)) (M : Submodule (𝓞 E) (Sp E (n + c)))
    (hM : ∀ v, v ∈ M ↔ ∀ l, IntAt P (v l)) {g : Sp E n ≃ₗ[E] Sp E n} (hg : g ∈ GLint E n P) :
    twZrExt (c := c) g ∈ stabL E (n + c) M := by sorry
