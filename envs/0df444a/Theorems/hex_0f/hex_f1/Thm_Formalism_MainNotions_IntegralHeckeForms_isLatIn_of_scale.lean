-- Prove2me | Theorems.hex_0f.hex_f1.Thm_Formalism_MainNotions_IntegralHeckeForms_isLatIn_of_scale
-- name    : Formalism.MainNotions.IntegralHeckeForms.isLatIn_of_scale
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:41:56.66755+00:00
-- url     : https://prove2.me/theorems/0ff1d511-888e-5a0c-9451-d22b400b82bd
-- title:
--   Integral Hecke Forms: is Lat In of scale
-- statement:
--   The Integral Hecke Forms construction uses the is Lat In of scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CommutingEndomorphismPreservesInvariants.lean#L962-L969
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CommutingEndomorphismPreservesInvariants.lean#L962-L969

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_5f.hex_d2.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCutOperator
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_c0.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWExportTransfer
import Definitions.hex_e7.hex_f3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWLengthBaseChange
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
open Formalism.IrreducibleCountingLemmas

theorem Formalism.MainNotions.IntegralHeckeForms.isLatIn_of_scale {R U : Type} [CommRing R] [AddCommGroup U] [Module R U]
    (hU : ∀ (r : R) (x : U), r ≠ 0 → r • x = 0 → x = 0) (c : R) (hc : c ≠ 0) (P V : Submodule R U)
    (hP : P ≤ V) (h : IsLatIn (TW.scaleLat c P) V) : IsLatIn P V := by sorry
