-- Prove2me | Theorems.hex_22.hex_97.Thm_GlobalTheory_GenSpread_exists_isLB_of_isLimit
-- name    : GlobalTheory.GenSpread.exists_isLB_of_isLimit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:48:37.952126+00:00
-- url     : https://prove2.me/theorems/2297e09c-686b-5bcf-88f4-aacf45ddf856
-- title:
--   Gen Spread: exists is LB of is Limit
-- statement:
--   The Gen Spread construction uses the exists is LB of is Limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/LineBundleSpreadsOutFromGenericFibreProper.lean#L37-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/LineBundleSpreadsOutFromGenericFibreProper.lean#L37-L77

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_51.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSpreadsOutFromGenericFibreProper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.GenSpread
set_option backward.isDefEq.respectTransparency false
variable {I : Type} [SmallCategory I] [IsCofiltered I]
  (D : I ⥤ Scheme.{0}) {X : Scheme.{0}} (π : ∀ i, X ⟶ D.obj i)
  (w : ∀ {i j} (f : i ⟶ j), π i ≫ D.map f = π j) (hc : IsLimit (schemeConeOfFamily D π w))
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
include hc

theorem GlobalTheory.GenSpread.exists_isLB_of_isLimit {i : I} [CompactSpace (D.obj i)] (M : LB (D.obj i)) [Finite M.ι]
    (hM : ∀ a b c, IsCompact ((M.U a ⊓ M.U b ⊓ M.U c : (D.obj i).Opens) : Set (D.obj i)))
    (hcov : ∀ y : X, ∃ a, π i y ∈ M.U a)
    (h : ∀ (y : X) a b c, π i y ∈ M.U a → π i y ∈ M.U b → π i y ∈ M.U c →
      gm (π i) y _ (M.g a b) * gm (π i) y _ (M.g b c) = gm (π i) y _ (M.g a c)) :
    ∃ (j : I) (f : j ⟶ i), (M.pull (D.map f)).IsLB := by sorry
