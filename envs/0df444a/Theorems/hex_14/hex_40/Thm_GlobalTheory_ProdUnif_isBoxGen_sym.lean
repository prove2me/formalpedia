-- Prove2me | Theorems.hex_14.hex_40.Thm_GlobalTheory_ProdUnif_isBoxGen_sym
-- name    : GlobalTheory.ProdUnif.isBoxGen_sym
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:23:16.549433+00:00
-- url     : https://prove2.me/theorems/14402e8f-aa5a-5266-a2d1-793e1641cff0
-- title:
--   Prod Unif: is Box Gen sym
-- statement:
--   The Prod Unif construction uses the is Box Gen sym property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStrBoxOfIsSumDeg.lean#L49-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStrBoxOfIsSumDeg.lean#L49-L59

import Mathlib
import Definitions.hex_6a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBoxGenOfSection
import Definitions.hex_f8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStrBoxOfIsSumDeg
import Theorems.hex_06.hex_c0.Thm_GlobalTheory_PrincipalIntegral_sym

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam GlobalTheory.MumProd GlobalTheory.ProdUnif
open GlobalTheory GlobalTheory.ProdUnif
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.SumDeg
variable {R : Type} [CommRing R] [IsDomain R] {D D₁ D₂ : DegPre R} (p₁ : D.P.A ⟶ D₁.P.A) (p₂ : D.P.A ⟶ D₂.P.A)
  [IsMonHom p₁] [IsMonHom p₂] (w : LB.Iso D.P.L (extLB D₁.P.L D₂.P.L p₁.left p₂.left))

theorem GlobalTheory.ProdUnif.isBoxGen_sym (hw : w.IsGen) : IsBoxGen w p₁.left p₂.left D.sym D₁.sym D₂.sym := by sorry
