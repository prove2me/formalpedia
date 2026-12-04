-- Prove2me | Theorems.hex_00.hex_83.Thm_Formalism_L2_Col_qdat_tied
-- name    : Formalism.L2.Col.qdat_tied
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:03:30.003023+00:00
-- url     : https://prove2.me/theorems/00839f7c-ac03-5d5a-b6a8-94f517c4e058
-- title:
--   Col: qdat tied
-- statement:
--   The Col construction uses the qdat tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsSel.lean#L66-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsSel.lean#L66-L77

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.EigenvalueLevelCeiling
variable {X : Fields} (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
variable {sel}

theorem Formalism.L2.Col.qdat_tied (hsel : IsSel X sel) :
    QDat.TiedTo (⟨QE sel (mu : Chr X.F X.E X.K), fun P => resChar (mu : Chr X.F X.E X.K) P.1⟩ : QDat X) (mu : Chr X.F X.E X.K) := by sorry
