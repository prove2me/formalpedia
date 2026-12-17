-- Prove2me | Theorems.hex_23.hex_56.Thm_GlobalTheory_ShFam_GalCarry_prod_grSq_push
-- name    : GlobalTheory.ShFam.GalCarry.prod_grSq_push
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:54:26.580478+00:00
-- url     : https://prove2.me/theorems/235609ac-9e1a-504c-9b12-774cb8c5b649
-- title:
--   Gal Carry: prod gr Sq push
-- statement:
--   The Gal Carry construction uses the prod gr Sq push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedGenericRelationDegrees.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedGenericRelationDegrees.lean#L20-L26

import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_e3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedGenericRelationDegrees
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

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
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry
open GlobalTheory.ShFam GlobalTheory.GradedNorm GlobalTheory.ProjVar.Var
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}

theorem GlobalTheory.ShFam.GalCarry.prod_grSq_push (T : Tw Z) {σ : c.F →+* ℂ} (G G' : EigMet Z σ) (n n' : Letter Dw → ℤ)
    (hn : ∀ z, n' (T.letter z) = n z) (y q : CxPts (genStr Z) σ) (hq : q = T.pt y) (hM : T.MetAt y G G')
    (g : EigFrame Z σ (y.1 ≫ genι Z)) (g' : EigFrame Z σ (q.1 ≫ genι Z)) (hp : T.Push g g') :
    ∏ z : Letter Dw, grSq (G.gram q g' z.1) z.2 ^ n z = ∏ z : Letter Dw, grSq (G'.gram y g z.1) z.2 ^ n' z := by sorry
