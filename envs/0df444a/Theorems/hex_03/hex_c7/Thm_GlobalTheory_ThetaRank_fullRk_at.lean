-- Prove2me | Theorems.hex_03.hex_c7.Thm_GlobalTheory_ThetaRank_fullRk_at
-- name    : GlobalTheory.ThetaRank.fullRk_at
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:02:30.702664+00:00
-- url     : https://prove2.me/theorems/03c7189f-4e8f-52a4-88cf-ce9e3a87fab2
-- title:
--   Theta Rank: full Rk at
-- statement:
--   The Theta Rank construction uses the full Rk at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexRationalTmulCoord.lean#L467-L481
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexRationalTmulCoord.lean#L467-L481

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

theorem GlobalTheory.ThetaRank.fullRk_at (E : ExpDat Y) (i : X.Tw) (j : ℕ) (b : Bool) (k : ℕ) (C : ClassAt Y i j b k ∅ 1)
    (Z : CxAt Y i j b k ∅ 1) (h0 : C.ClassSum (Y.MtLat i j b k ∅ 1) (Y.thP i j b k ∅ 1))
    (hR : SeriesRational Y E i j b k C) (h1 : Z.OrthSum (allK Y i j b k))
    (h2 : Z.PosScalar (Y.thP i j b k ∅ 1)) (h3 : Z.GoodProj (allK Y i j b k) (eK Y i j b k)) :
    FullRk Y E i j b (SgJ Y E i j b) := by sorry
