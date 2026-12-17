-- Prove2me | solution 1 for GlobalTheory.T.twisted_generic_relation_degrees
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:44:36.504831+00:00
-- url     : https://prove2.me/submissions/7535263e-ba1c-48bd-af8b-f5fc0280a05f

import Mathlib
import Definitions.hex_e3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedGenericRelationDegrees
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_e5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedGenericRelationDegreesStatement
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_78.hex_9a.Thm_GlobalTheory_ShFam_GalCarry_pn_met_carry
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
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) (T : Tw Z) (F : Type) [Field F] [NumberField F] (e : F ≃+* c.F) (C C' : FlagCpt Z e) (φ : C.Y.X ≅ C'.Y.X) (ψ : C'.Y.Fn →+* C.Y.Fn) (t₀ : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → C.Y.Fnˣ) (n n' : Letter Dw → ℤ) (σ : F →+* ℂ) (G G' : EigMet Z (embOf e σ)), T.LocRel C C' φ ψ t₀ → (∀ z, n' (T.letter z) = n z) → (∀ y, T.MetAt y G G') → ∀ (p : GlobalTheory.TrueGeo.Pts C.Y σ) (p' : GlobalTheory.TrueGeo.Pts C'.Y σ), p'.1 = p.1 ≫ φ.hom → ∀ g : C'.Y.Fnˣ, (divOf C' n).IsEqn (under p') g → (GlobalTheory.TrueGeo.cxSt F).pn C.Y σ (divOf C n') (C.met G' n') ((GlobalTheory.TrueGeo.cxSt F).cx C.Y σ ((Units.map (ψ : C'.Y.Fn →* C.Y.Fn) g * prodPow t₀ n)⁻¹ : C.Y.Fnˣ)) p = (GlobalTheory.TrueGeo.cxSt F).pn C'.Y σ (divOf C' n) (C'.met G n) ((GlobalTheory.TrueGeo.cxSt F).cx C'.Y σ (g⁻¹ : C'.Y.Fnˣ)) p' := by
  first | exact @GlobalTheory.ShFam.GalCarry.pn_met_carry | exact GlobalTheory.ShFam.GalCarry.pn_met_carry | (intros; apply GlobalTheory.ShFam.GalCarry.pn_met_carry <;> assumption)
end _root_.GlobalTheory.T
