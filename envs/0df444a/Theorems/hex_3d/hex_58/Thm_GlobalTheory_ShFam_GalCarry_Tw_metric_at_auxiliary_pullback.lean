-- Prove2me | Theorems.hex_3d.hex_58.Thm_GlobalTheory_ShFam_GalCarry_Tw_metric_at_auxiliary_pullback
-- name    : GlobalTheory.ShFam.GalCarry.Tw.metric_at_auxiliary_pullback
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:50:04.112835+00:00
-- url     : https://prove2.me/theorems/3d580ac3-ec3b-5c07-a3e5-9b39d834ddda
-- title:
--   Tw: metric at auxiliary pullback
-- statement:
--   The Tw construction uses the metric at auxiliary pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAuxiliaryMetricPullback.lean#L119-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAuxiliaryMetricPullback.lean#L119-L125

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_5e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAuxiliaryMetricPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option autoImplicit false
noncomputable section
open Limits MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.PullbackSections GlobalTheory.LieMet
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry GlobalTheory.ShFam.GalCarry.Tw
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  (T : Tw Z) {σ : c.F →+* ℂ}
variable (h : ∀ y : CxPts (genStr Z) σ, TanM (y.1 ≫ genι Z) Z.t.G →ₗ[ℂ] TanM (y.1 ≫ genι Z) Z.t.G →ₗ⋆[ℂ] ℂ)
variable [SmoothOfRelativeDimension Dw.dim (genStr Z)]

theorem GlobalTheory.ShFam.GalCarry.Tw.metric_at_auxiliary_pullback (x : OddPrimesWithRootsOfUnity Z) (y : CxPts (genStr Z) σ) :
    T.MetAt y (x.eigMet σ) ((T.auxiliary_data_pullback x).eigMet σ) := by sorry
