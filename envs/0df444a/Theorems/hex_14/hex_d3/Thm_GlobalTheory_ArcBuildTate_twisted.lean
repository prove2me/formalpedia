-- Prove2me | Theorems.hex_14.hex_d3.Thm_GlobalTheory_ArcBuildTate_twisted
-- name    : GlobalTheory.ArcBuildTate.twisted
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T14:08:34.086497+00:00
-- url     : https://prove2.me/theorems/14d338cf-460a-5561-a749-3901355eef62
-- title:
--   Arc Build Tate: twisted
-- statement:
--   The Arc Build Tate construction uses the twisted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DvrArcExtensionSpecial.lean#L23-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DvrArcExtensionSpecial.lean#L23-L69

import Mathlib
import Definitions.hex_99.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmIdempotentAddStarEqOne
import Definitions.hex_86.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRationalTateIsomorphismStatement
import Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrArcExtensionTateStatement
import Definitions.hex_f5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrArcExtensionSpecial
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.TorRef
open ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.TauTwist GlobalTheory.ArcBuild
noncomputable section
open GlobalTheory GlobalTheory.ArcBuildTate

theorem GlobalTheory.ArcBuildTate.twisted : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (T : CDVR) (y : Sp T.V ⟶ Y.X) (t : SAB H (Sp T.V)) (m : SABMap t Y.t y) (P : PELUnif (maximalIdeal T.V) t) (ϖ : T.V) (hϖ : Irreducible ϖ) (hdiv : ∀ a a', (2 * l.M' : ℤ) ∣ GlobalTheory.ArcBuild.beF P hϖ a a') (hL : GlobalTheory.ArcExt.LevelReps Y y t m P) (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing T.V) F], letI := H.starRing; ∀ (I : TateIsoQ D P.D.toPre P.oD F), (∀ a q, QkExt (algebraMap _ F) (hL.1 a).choose q → Out.QkPt.Equiv P.D.toPre F q (I.ev l.A a)) → (∀ a (ha : a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La)), ∀ q, QkExt (algebraMap _ F) (hL.2 a ha).choose q → Out.QkPt.Equiv P.D.toPre F q (I.ev l.M a)) → ∃ I' : TateIsoQ D (GlobalTheory.ArcBuild.D0 P hϖ) (GlobalTheory.ArcBuild.oa0 P hϖ) F, I'.ζ = I.ζ ∧ (∀ a q, QkExt (algebraMap _ F) (GlobalTheory.ArcBuild.twistedLevelPointsOfLattice P hϖ Y y m hdiv hL a) q → Out.QkPt.Equiv (GlobalTheory.ArcBuild.D0 P hϖ) F q (I'.ev l.A a)) ∧ ∀ a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La), ∀ q, QkExt (algebraMap _ F) (GlobalTheory.ArcBuild.eta0 P hϖ Y y m hdiv hL a) q → Out.QkPt.Equiv (GlobalTheory.ArcBuild.D0 P hϖ) F q (I'.ev l.M a) := by sorry
