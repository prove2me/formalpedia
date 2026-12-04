-- Prove2me | Theorems.hex_2e.hex_2b.Thm_Formalism_L2_Col_ciEntB_join0
-- name    : Formalism.L2.Col.ciEntB_join0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:19:22.844682+00:00
-- url     : https://prove2.me/theorems/2e2b714d-4beb-502f-84bf-2f1e462dafb8
-- title:
--   Col: ci Ent B join0
-- statement:
--   The Col construction uses the ci Ent B join0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L1412-L1416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L1412-L1416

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

theorem Formalism.L2.Col.ciEntB_join0 {E : Type} [Field E] [NumberField E] [StarRing E] (q : ℕ) (x₀ : HomE E (Examples₂.R0.N 0) (Examples₂.R0.N (0 + 1)))
    (y' : Sp E (Examples₂.R0.N (0 + 1))) {p p' : ℕ} (hp : p < Examples₂.R0.N (0 + 1)) (hp' : p' ≤ Examples₂.R0.N 0) :
    LocE.entB q Examples₂.R0.k (cOf Examples₂.R0 0) (Examples₂.R0.N 0) (cOf Examples₂.R0 (0 + 1)) (Examples₂.R0.N (0 + 1)) (fun i => i + 1) (fun i => i + 1)
      (joinCol (c' := cOf Examples₂.R0 0) (c := cOf Examples₂.R0 (0 + 1)) x₀ y') p p' = if h : p' < Examples₂.R0.N 0 then x₀ (Pi.single ⟨p', h⟩ 1) ⟨p, hp⟩ else (q : E) * y' ⟨p, hp⟩ := by sorry
