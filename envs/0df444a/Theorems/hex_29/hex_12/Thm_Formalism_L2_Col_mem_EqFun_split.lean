-- Prove2me | Theorems.hex_29.hex_12.Thm_Formalism_L2_Col_mem_EqFun_split
-- name    : Formalism.L2.Col.mem_EqFun_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:02:33.764099+00:00
-- url     : https://prove2.me/theorems/29129d63-2aa9-54e9-9e14-b522dd1dc883
-- title:
--   Col: mem Eq Fun split
-- statement:
--   The Col construction uses the mem Eq Fun split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsLemmas.lean#L627-L652
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsLemmas.lean#L627-L652

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {n r : ℕ}
variable {SG0 Q : Finset (HeightOneSpectrum (𝓞 X.E))}

theorem Formalism.L2.Col.mem_EqFun_split {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))} (C : CoefPk X n (DecoSet X.E n ST SG))
    {ι : GLG X.E r SG0 →* GLG X.E n SG} {ΛP ΛK : LevFam X.E X.K n SG} {Λ0 : LevFam X.E X.K r SG0}
    (H : LevFam.Split ι ΛP ΛK Λ0) (φ : DecoSet X.E n ST SG → C.V) :
    φ ∈ (formGSD C ΛP).EqFun ↔ φ ∈ (formGSD C ΛK).EqFun ∧
      ∀ a : ↥Λ0.grp, trF X n ST SG C.V (ι a.1) φ = (((Λ0.chr a)⁻¹ : X.Kˣ) : X.K) • φ := by sorry
