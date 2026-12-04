-- Prove2me | Theorems.hex_36.hex_7c.Thm_Formalism_L2_Col_ciMem_flagG
-- name    : Formalism.L2.Col.ciMem_flagG
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:31:53.537539+00:00
-- url     : https://prove2.me/theorems/367cb80f-bd84-503b-b1ad-0bffaa8a8bba
-- title:
--   Col: ci Mem flag G
-- statement:
--   The Col construction uses the ci Mem flag G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L434-L438
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L434-L438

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
variable (P q)

theorem Formalism.L2.Col.ciMem_flagG {k₀ n c s : ℕ} (v : Sp E (n + c)) :
    v ∈ LocE.flagG P q k₀ n c s ↔ ∀ l : Fin (n + c),
      IntAt P (((q : E) ^ (LocE.scE n (fun i => i + 1) l.1 + if s ≤ LocE.fPos k₀ c n l.1 then 1 else 0))⁻¹ * v l) := by sorry
