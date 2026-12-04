-- Prove2me | Theorems.hex_1c.hex_b4.Thm_Formalism_L2_Col_ciGrp_mem
-- name    : Formalism.L2.Col.ciGrp_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:21:34.322129+00:00
-- url     : https://prove2.me/theorems/1cb43425-76a0-5660-866e-7fbfff9f5c43
-- title:
--   Col: ci Grp mem
-- statement:
--   The Col construction uses the ci Grp mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L768-L852
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L768-L852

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

theorem Formalism.L2.Col.ciGrp_mem (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) {k₀ r0 t n c a : ℕ} {bl : List ℕ}
    (hfr : c = 0 ∨ k₀ = n) (hr0 : r0 ≤ n + c) (hsa : ∀ s, s < r0 → s < n → s < a)
    (hst : ∀ i, r0 + i * t ≤ a ∨ n ≤ r0 + i * t) (hbar : GL (Fin n) (𝓞 E ⧸ P.asIdeal))
    (hh : hbar ∈ uniUT n (𝓞 E ⧸ P.asIdeal) a bl) :
    ∃ g ∈ Loc.prX (Loc.Cbe (LocE.JG P q k₀ r0 t n c) 1), ∀ x ∈ stdAt E n P, redV P (g x) = hbar.1.mulVec (redV P x) := by sorry
