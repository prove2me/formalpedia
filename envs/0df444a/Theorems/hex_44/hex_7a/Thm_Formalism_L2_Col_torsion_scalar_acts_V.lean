-- Prove2me | Theorems.hex_44.hex_7a.Thm_Formalism_L2_Col_torsion_scalar_acts_V
-- name    : Formalism.L2.Col.torsion_scalar_acts_V
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:53:19.963782+00:00
-- url     : https://prove2.me/theorems/447a0982-b318-5d25-936d-742fc6f40f5e
-- title:
--   Col: torsion scalar acts V
-- statement:
--   The Col construction uses the torsion scalar acts V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L748-L757
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L748-L757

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

theorem Formalism.L2.Col.torsion_scalar_acts_V (hX : X.Ok) (j : ℕ) (ζ : NumberField.Units.torsion X.E) :
    (mtVal W j (rowSG Pr sel mu)).rho (v0sc hX.conjE R.nV ζ) = ((v0cV W j ζ : X.Kˣ) : X.K) • 1 := by sorry
