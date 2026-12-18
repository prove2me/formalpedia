-- Prove2me | Theorems.hex_2d.hex_bb.Thm_GlobalTheory_CompanionTheory_HtLink_htat_link_of
-- name    : GlobalTheory.CompanionTheory.HtLink.htat_link_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:05:51.888633+00:00
-- url     : https://prove2.me/theorems/2dbbdd77-30c4-522a-bb27-d237a189551c
-- title:
--   Ht Link: htat link of
-- statement:
--   The Ht Link construction uses the htat link of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HtatLinkOf.lean#L25-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HtatLinkOf.lean#L25-L89

import Mathlib
import Definitions.hex_94.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowValIntCast
import Definitions.hex_8e.hex_74.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLat
import Definitions.hex_79.hex_26.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatPol
import Definitions.hex_87.hex_cd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLev
import Definitions.hex_78.hex_77.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatReg
import Definitions.hex_70.hex_9c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Hcptgen
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_78.hex_a2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfSec
import Definitions.hex_5e.hex_55.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_BtLink
import Definitions.hex_b8.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HtatLinkOf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5f.hex_99.Thm_GlobalTheory_T_HTChartExists_holds
import Theorems.hex_4b.hex_02.Thm_GlobalTheory_T_hodge_tate_chart_integral
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HtLink
open PositivityTheory.HtPt PositivityTheory.HtPt.Htat
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles

theorem GlobalTheory.CompanionTheory.HtLink.htat_link_of (h758 : type_of% @GlobalTheory.T.HTChartExists_holds) (h576 : type_of% @GlobalTheory.T.hodge_tate_chart_integral) :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (p : ℕ) [Fact p.Prime] (hpS : p ∈ S) (hpq : 0 < D.p + D.q) (o : Type) [CommRing o] [Algebra o Ω] (ho : ∀ x : Ω, x ∈ (algebraMap o Ω).range ↔ ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ x = (a : Ω) / (b : Ω)), ∃ (Dc : ∀ s : {s : ∀ k, J k // mseg y s ≠ 0}, HTChart (chartRing o (mseg y) s.1) Ω (cmConj E) p (𝔐.R p) (D.p + D.q) (Module.Dual Ω 𝔐.Li)), IsHTFamily 𝔐 p o Dc ∧ ∀ (s : {s : ∀ k, J k // mseg y s ≠ 0}) (κ : chartRing o (mseg y) s.1), PointHT → IsCp p (κ : Ω) → (Dc s).HasTestPoints κ := by sorry
