-- Prove2me | Theorems.hex_0a.hex_5e.Thm_Formalism_L2_Col_twIntAt_pow_inv
-- name    : Formalism.L2.Col.twIntAt_pow_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T17:21:05.373028+00:00
-- url     : https://prove2.me/theorems/0a5ee5d0-a454-594f-b3bb-2a0bf2e98834
-- title:
--   Col: tw Int At pow inv
-- statement:
--   The Col construction uses the tw Int At pow inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwMain.lean#L29-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwMain.lean#L29-L39

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_9e.hex_51.Def_Formalism_LocalToGlobal_Columns_ChainTwMain
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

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
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {m2 : ℕ}
open Classical

theorem Formalism.L2.Col.twIntAt_pow_inv {P : HeightOneSpectrum (𝓞 X.E)} {z : X.E} {B : ℕ} (hB : 1 ≤ B) (hq : (qOf P : X.E) ≠ 0)
    (hz : IntAt P (((qOf P : X.E) ^ B)⁻¹ * z)) : IntAt P (((qOf P : X.E) ^ 1)⁻¹ * z) := by sorry
