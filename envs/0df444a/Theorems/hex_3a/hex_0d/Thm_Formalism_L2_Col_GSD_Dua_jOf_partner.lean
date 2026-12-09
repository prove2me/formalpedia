-- Prove2me | Theorems.hex_3a.hex_0d.Thm_Formalism_L2_Col_GSD_Dua_jOf_partner
-- name    : Formalism.L2.Col.GSD.Dua.jOf_partner
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:14:54.983812+00:00
-- url     : https://prove2.me/theorems/3a0d60a8-d907-50d5-99d4-024413d2cefc
-- title:
--   Dua: j Of partner
-- statement:
--   The Dua construction uses the j Of partner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedPer.lean#L150-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedPer.lean#L150-L162

import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Definitions.hex_b3.hex_4e.Def_Formalism_LocalToGlobal_Columns_RecordInst
import Definitions.hex_ca.hex_6d.Def_Formalism_LocalToGlobal_Columns_TiedPer
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
open Formalism.L2.Col.GSD
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Col.GSD.Dua
variable {S S' : GSD K} (P : Dua S S') (σ : K →+* ℂ)
variable {σ} (E : S.Ev σ) {ι : Type} [Fintype ι]

theorem Formalism.L2.Col.GSD.Dua.jOf_partner (h : S.Ok) (hG : IsUnit E.gram.det) (b : Basis ι K S'.EqFun) (φ : S.EqFun) :
    ∃ z, P.jOf E b z = E.emb φ := by sorry
