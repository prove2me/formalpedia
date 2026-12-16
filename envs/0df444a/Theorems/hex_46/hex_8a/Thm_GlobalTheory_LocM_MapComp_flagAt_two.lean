-- Prove2me | Theorems.hex_46.hex_8a.Thm_GlobalTheory_LocM_MapComp_flagAt_two
-- name    : GlobalTheory.LocM.MapComp.flagAt_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:25:39.930744+00:00
-- url     : https://prove2.me/theorems/468aac20-48c5-5e9b-bdd9-2235d8d8b6d6
-- title:
--   Map Comp: flag At two
-- statement:
--   The Map Comp construction uses the flag At two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RingHomExtValuationSubring.lean#L282-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RingHomExtValuationSubring.lean#L282-L295

import Mathlib
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
import Definitions.hex_a9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingHomExtValuationSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.LieLocBasis GlobalTheory.ShFam.EigLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (IsUnivChart sp)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.MapComp
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
variable {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}

theorem GlobalTheory.LocM.MapComp.flagAt_two (Z : Mdl Y i₀) {k : Type} [Field k] {w : Sp k ⟶ Z.X} {u v : Vecs Dw (Y Z.i).t k}
    (hu : Z.FlagAt w u) (hv : Z.FlagAt w v) : ∃ f : Z.i.c.F →+* k, IsFrame (Y Z.i).t f (w ≫ Z.π) u ∧
      IsFrame (Y Z.i).t f (w ≫ Z.π) v ∧ SameFlag Z.ty (Y Z.i).t (w ≫ Z.π) u v := by sorry
