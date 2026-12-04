-- Prove2me | Theorems.hex_14.hex_e8.Thm_Formalism_L2_Col_torsionCenter_scalar_X
-- name    : Formalism.L2.Col.torsionCenter_scalar_X
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:49:15.992157+00:00
-- url     : https://prove2.me/theorems/14e8c2f9-4e33-5dda-bfa8-cd2c5da8607f
-- title:
--   Col: torsion Center scalar X
-- statement:
--   The Col construction uses the torsion Center scalar X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L759-L778
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L759-L778

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular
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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)

theorem Formalism.L2.Col.torsionCenter_scalar_X (hX : X.Ok) (ζ : NumberField.Units.torsion X.E) (φ : (mtildeKGSD W Ch sel mu).EqFun) :
    g0HatRepEqFunX W Ch sel mu (v0Z Pr.vGs R.r ζ) φ = ((torsionScalarCharacterAtBase W Ch sel mu ζ : X.Kˣ) : X.K) • φ := by sorry
