-- Prove2me | Theorems.hex_11.hex_e7.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_UAxis_one_fst__184b6207184a
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_UAxis_one_fst__184b6207184a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T15:56:40.324276+00:00
-- url     : https://prove2.me/theorems/11e7a276-3e3b-531d-9fa9-efc53462de60
-- title:
--   P2 M Global Theory Companion Theory Ar Flat Fr Gauge UAxis one fst  184b6207184a: P2 M Global Theory Companion Theory Ar Flat Fr Gauge UAxis one fst  184b6207184a
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat Fr Gauge UAxis one fst  184b6207184a construction uses the P2 M Global Theory Companion Theory Ar Flat Fr Gauge UAxis one fst  184b6207184a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianQuotientGaugeUnit.lean#L213-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianQuotientGaugeUnit.lean#L213-L216

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_78.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientLineBundleGauge
import Definitions.hex_2c.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjointRelationGeneratorCorrStatement
import Definitions.hex_8d.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermJetLiftStatement
import Definitions.hex_76.hex_a1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermFunPf
import Definitions.hex_a3.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGaugeUnit
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdTr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X : Scheme.{0}} (t : SAB H X)
  {k : Type} [Field k] (x : Sp k ⟶ X)

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_UAxis_one_fst__184b6207184a {R : Type} [CommRing R] [Algebra k R] :
    (1 : overAt (𝟙 (Sp k)) R ⟶ GF t x).left ≫ pullback.fst t.G.hom x = (1 : overAt x R ⟶ t.G).left := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«FrGauge».«UAxis».«one_fst'» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_UAxis_one_fst__184b6207184a
