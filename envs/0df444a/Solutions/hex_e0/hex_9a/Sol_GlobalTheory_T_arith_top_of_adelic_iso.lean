-- Prove2me | solution 1 for GlobalTheory.T.arith_top_of_adelic_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:22:58.357518+00:00
-- url     : https://prove2.me/submissions/27a4382c-6f9c-4051-be0b-742818e07898

import Mathlib
import Definitions.hex_d9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithTopOfAdelicIso
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_19.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithTopOfAdelicIsoStatement
import Theorems.hex_1e.hex_e0.Thm_GlobalTheory_ShFam_GalCarry_isArTop_of_adlIso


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
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (C : GlobalTheory.TrueGeo.CxSt F) (Y Y' : Var F) (A : GlobalTheory.TrueGeo.Adl C Y) (A' : GlobalTheory.TrueGeo.Adl C Y') (φ : Y.X ≅ Y'.X) (ψ : Y'.Fn →+* Y.Fn) (u : Y.Fnˣ), AdlIso A A' φ ψ u → A.deg = A'.deg → ∀ t : ℝ, A'.IsArTop t → A.IsArTop t := by
  first | exact @GlobalTheory.ShFam.GalCarry.isArTop_of_adlIso | exact GlobalTheory.ShFam.GalCarry.isArTop_of_adlIso | (intros; apply GlobalTheory.ShFam.GalCarry.isArTop_of_adlIso <;> assumption)
end _root_.GlobalTheory.T
