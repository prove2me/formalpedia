-- Prove2me | Theorems.hex_0e.hex_eb.Thm_Formalism_L2_Col_ciEntB_join
-- name    : Formalism.L2.Col.ciEntB_join
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:22:29.818554+00:00
-- url     : https://prove2.me/theorems/0eebb7f5-164d-5ef0-9444-8fe72de959de
-- title:
--   Col: ci Ent B join
-- statement:
--   The Col construction uses the ci Ent B join property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L1330-L1368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L1330-L1368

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
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.ciEntB_join {k₀ n' c' n c : ℕ} (hk : k₀ = n') (hc' : c' = 1) (hc : c = 0) (x₀ : HomE E n' n) (y' : Sp E n)
    {p p' : ℕ} (hp : p < n) (hp' : p' ≤ n') :
    LocE.entB q k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) (joinCol (c' := c') (c := c) x₀ y') p p' =
      if h : p' < n' then x₀ (Pi.single ⟨p', h⟩ 1) ⟨p, hp⟩ else (q : E) * y' ⟨p, hp⟩ := by sorry
