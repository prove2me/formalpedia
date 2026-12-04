-- Prove2me | Theorems.hex_1a.hex_b8.Thm_PositivityTheory_ThKClose_Partner_partner_of_small
-- name    : PositivityTheory.ThKClose.Partner.partner_of_small
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:01:28.051187+00:00
-- url     : https://prove2.me/theorems/1ab858d1-8e18-5b3e-b4e7-c5fdb841af8c
-- title:
--   Partner: partner of small
-- statement:
--   The Partner construction uses the partner of small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/WeilDomination/MatchEx.lean#L111-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/WeilDomination/MatchEx.lean#L111-L137

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_eb.hex_0f.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_IsLocallyConstantFinprodEvalV
import Definitions.hex_3d.hex_b3.Def_Development_WeilBound_ThetaLifts_WeilDomination_MatchEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKClose PositivityTheory.ThKClose.Partner
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {R : RealMaps F a a'} {Rf : FinMaps F a a'}

theorem PositivityTheory.ThKClose.Partner.partner_of_small (hM : IsMatched B G X om om' R Rf) {Φ'} (hΦ' : Φ' ∈ PolData B G.M') :
    ∃ Φ, PolMatch B G X R Rf Φ Φ' := by sorry
