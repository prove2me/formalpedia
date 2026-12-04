-- Prove2me | Theorems.hex_22.hex_49.Thm_GlobalTheory_ThetaFrameCompare_exists_tied
-- name    : GlobalTheory.ThetaFrameCompare.exists_tied
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:22:41.553175+00:00
-- url     : https://prove2.me/theorems/2249c824-f920-59fa-bebe-54d9e889ecad
-- title:
--   Theta Frame Compare: exists tied
-- statement:
--   The Theta Frame Compare construction uses the exists tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ThetaFrameAllOfThetaFrame.lean#L159-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ThetaFrameAllOfThetaFrame.lean#L159-L170

import Mathlib
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d8.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfS
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_02.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaFramePullback
import Definitions.hex_7d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaFrameAllOfThetaFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ThetaFrameCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.ThetaFramePullback
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
variable {T : CDVR} {x : Sp T.Fr ⟶ Xo.X} {G : SAB H (Sp T.V)}
variable {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}

theorem GlobalTheory.ThetaFrameCompare.exists_tied (Y : Model Xo c β) {ξ : Sp T.V ⟶ Y.X} {z : Sp T.Fr ⟶ Xo.XF c}
    (hz : z ≫ Y.j = spMap (algebraMap T.V T.Fr) ≫ ξ) (mG : SABMap G Y.t ξ) (t' : SAB H (Sp T.Fr))
    (m₂ : SABMap t' G (spMap (algebraMap T.V T.Fr))) :
    ∃ m₁ : SABMap t' Xo.univ.t (z ≫ pullback.fst _ _), Tied Y z mG m₁ m₂ := by sorry
