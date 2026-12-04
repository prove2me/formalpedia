-- Prove2me | Theorems.hex_0e.hex_fd.Thm_P2M_Formalism_L2_Col_intAt_of_redP_ne_zero__cdf60ef3f70a
-- name    : P2M_Formalism_L2_Col_intAt_of_redP_ne_zero__cdf60ef3f70a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:19:28.016577+00:00
-- url     : https://prove2.me/theorems/0efd89ad-bfb9-5320-aaa5-12272dda6ecc
-- title:
--   P2 M Formalism L2 Col int At of red P ne zero  cdf60ef3f70a: P2 M Formalism L2 Col int At of red P ne zero  cdf60ef3f70a
-- statement:
--   The P2 M Formalism L2 Col int At of red P ne zero  cdf60ef3f70a construction uses the P2 M Formalism L2 Col int At of red P ne zero  cdf60ef3f70a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L1600-L1602
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L1600-L1602

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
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
variable {R : Ranks} (Ch : Chars X Pr R.m)

theorem P2M_Formalism_L2_Col_intAt_of_redP_ne_zero__cdf60ef3f70a {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {a : E} (h : redP P a ≠ 0) : IntAt P a := by sorry

alias «Formalism».«L2».«Col».«intAt_of_redP_ne_zero₂» := P2M_Formalism_L2_Col_intAt_of_redP_ne_zero__cdf60ef3f70a
