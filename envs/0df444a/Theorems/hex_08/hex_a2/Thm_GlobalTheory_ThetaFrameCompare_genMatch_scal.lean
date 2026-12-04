-- Prove2me | Theorems.hex_08.hex_a2.Thm_GlobalTheory_ThetaFrameCompare_genMatch_scal
-- name    : GlobalTheory.ThetaFrameCompare.genMatch_scal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:32:00.422157+00:00
-- url     : https://prove2.me/theorems/08a239f8-bba8-59c1-b457-0eee8f3d5e98
-- title:
--   Theta Frame Compare: gen Match scal
-- statement:
--   The Theta Frame Compare construction uses the gen Match scal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ThetaFrameAllOfThetaFrame.lean#L98-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ThetaFrameAllOfThetaFrame.lean#L98-L115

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

theorem GlobalTheory.ThetaFrameCompare.genMatch_scal {t' : SAB H (Sp T.Fr)} {m₁ : SABMap t' Xo.univ.t x}
    {m₂ : SABMap t' G (spMap (algebraMap T.V T.Fr))} {θ θ' : LB.Sec G.PP.L} {s : LB.Sec (PPx x)}
    (h : GenMatch m₁ m₂ θ s) (a : T.V)
    (ha : ∀ i, θ'.f i = resG G.G.left le_top (G.G.hom.appTop.hom (toΓ T.V a)) * θ.f i) :
    GenMatch m₁ m₂ θ' (scalSec x (algebraMap T.V T.Fr a) s) := by sorry
