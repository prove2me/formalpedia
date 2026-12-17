-- Prove2me | solution 1 for GlobalTheory.T.twisted_relation_valuation_extends
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:23:41.767967+00:00
-- url     : https://prove2.me/submissions/cd90a2f4-9a4f-43e1-8e4a-d1e297c6c4d1

import Mathlib
import Definitions.hex_bc.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRelationValuationExtends
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_ac.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRelationValuationExtendsStatement
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_4f.hex_3a.Thm_GlobalTheory_ShFam_GalCarry_ptRel_spec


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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) (T : Tw Z) (F : Type) [Field F] (e : F ≃+* c.F) (C C' : FlagCpt Z e) (V : Type) [CommRing V] [IsDomain V] [ValuationRing V] (L : Type) [Field L] (ν : V →+* L) (k : Type) [Field k] (r : V →+* k) (q : Sp V ⟶ C.Y.X) (q' : Sp V ⟶ C'.Y.X), Function.Injective ν → RingHom.ker r = IsLocalRing.maximalIdeal V → T.PtRel C C' (spMap ν ≫ q) (spMap ν ≫ q') → T.PtRel C C' (spMap r ≫ q) (spMap r ≫ q') := by
  first | exact @GlobalTheory.ShFam.GalCarry.ptRel_spec | exact GlobalTheory.ShFam.GalCarry.ptRel_spec | (intros; apply GlobalTheory.ShFam.GalCarry.ptRel_spec <;> assumption)
end _root_.GlobalTheory.T
