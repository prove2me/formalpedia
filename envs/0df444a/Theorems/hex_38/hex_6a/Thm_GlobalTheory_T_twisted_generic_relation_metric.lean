-- Prove2me | Theorems.hex_38.hex_6a.Thm_GlobalTheory_T_twisted_generic_relation_metric
-- name    : GlobalTheory.T.twisted_generic_relation_metric
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:29:21.551452+00:00
-- url     : https://prove2.me/theorems/386a6815-7b4d-5fb6-aa6d-07a6b6ca2667
-- title:
--   T: twisted generic relation metric
-- statement:
--   The T construction uses the twisted generic relation metric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedGenericRelationMetric.lean#L210-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedGenericRelationMetric.lean#L210-L221

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_dc.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedGenericRelationMetric
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_MorAlg_IsPull_eqn
import Theorems.hex_06.hex_c0.Thm_GlobalTheory_PrincipalIntegral_sym
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support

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
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry GlobalTheory.ShFam.GalCarry.LgCarry

theorem GlobalTheory.T.twisted_generic_relation_metric : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) (T : Tw Z) (F : Type) [Field F] [NumberField F] (e : F ≃+* c.F) (C C' : FlagCpt Z e) (φ : C.Y.X ≅ C'.Y.X) (ψ : C'.Y.Fn →+* C.Y.Fn) (t₀ : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → C.Y.Fnˣ) (w : Sym E →₀ ℤ), T.LnPush → LgIndep C → TriEqn C → T.LocRel C C' φ ψ t₀ → (∀ a ∈ w.support, a.2.2.isLeft = true) → ∀ (v : HeightOneSpectrum (𝓞 F)) (ε : GlobalTheory.TrueGeo.Ext v) (y : GlobalTheory.TrueGeo.AlgPt C.Y) (y' : GlobalTheory.TrueGeo.AlgPt C'.Y), y'.1 = y.1 ≫ φ.hom → lgOf C (w.mapDomain T.sym) v ε y = lgOf C' w v ε y' + Real.log (ε.w (GlobalTheory.TrueGeo.valAt y.1 ((Units.map (ψ : C'.Y.Fn →* C.Y.Fn) (GlobalTheory.TrueGeo.eqn (divOf C' (expo Dw w)) (GlobalTheory.TrueGeo.below y'.1)) * prodPow t₀ (expo Dw w) * (GlobalTheory.TrueGeo.eqn (divOf C (expo Dw (w.mapDomain T.sym))) (GlobalTheory.TrueGeo.below y.1))⁻¹ : C.Y.Fnˣ) : C.Y.Fn))) := by sorry
