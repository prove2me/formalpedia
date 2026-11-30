-- Prove2me | Theorems.hex_05.hex_75.Thm_GlobalTheory_ThetaRank_thPsi_one_eq
-- name    : GlobalTheory.ThetaRank.thPsi_one_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:08:48.982158+00:00
-- url     : https://prove2.me/theorems/0575e5e6-a562-5581-9362-d16ceb7209d7
-- title:
--   Theta Rank: th Psi one eq
-- statement:
--   The Theta Rank construction uses the th Psi one eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexRationalTmulCoord.lean#L419-L429
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexRationalTmulCoord.lean#L419-L429

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ThetaSeriesDatumMemLevelTypeForms
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexRationalTmulCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaRank
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.IntegralHeckeForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)

theorem GlobalTheory.ThetaRank.thPsi_one_eq (i : X.Tw) (j : ℕ) (b : Bool) (k : ℕ) (Sg : Set (Y.Dat i j b)) :
    ThPsi Y i j b k ∅ 1 Sg = (Th Y i j b Sg).baseChange (X.Ok i k) := by sorry
