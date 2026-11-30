-- Prove2me | Theorems.hex_01.hex_f0.Thm_PositivityTheory_HtPt_Mb_LFlatten_Flatten_vb_on
-- name    : PositivityTheory.HtPt.Mb.LFlatten.Flatten.vb_on
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:27:04.99474+00:00
-- url     : https://prove2.me/theorems/01f07aac-12ea-5a49-bc8c-8322ff174b28
-- title:
--   Flatten: vb on
-- statement:
--   The Flatten construction uses the vb on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MbLFlatten.lean#L174-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MbLFlatten.lean#L174-L250

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_f3.hex_a3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLCentre
import Definitions.hex_a4.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_McCramer
import Definitions.hex_43.hex_c5.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLPulllocCentre
import Definitions.hex_a6.hex_22.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaBase
import Definitions.hex_4a.hex_96.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaSerre
import Definitions.hex_33.hex_f6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLFlatten
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mb PositivityTheory.HtPt.Mb.LFlatten PositivityTheory.HtPt.Mb.LFlatten.Flatten

theorem PositivityTheory.HtPt.Mb.LFlatten.Flatten.vb_on {o : Type} [CommRing o] {Ω : Type} [Field Ω] [Algebra o Ω] {κ : Type} [Finite κ] {x : κ → Ω}
    (M : PModel o x) {E : Type} [AddCommGroup E] [Module Ω E] (L : Lat M.ξ E) (V : Submodule Ω E)
    (hcoh : L.IsCohOn Set.univ) {d n r : ℕ} (b₀ : Module.Basis (Fin r) Ω V) (z : Fin n → V)
    (hz : ∀ c (p : Cpt M.ξ), InChart M.ξ x c p →
      L p = Submodule.span (regAt M.ξ p) (Set.range fun k => (x c ^ d)⁻¹ • (z k : E)))
    {X' : Scheme.{0}} {Ω' : Type} [Field Ω'] (ξ' : Spec (CommRingCat.of Ω') ⟶ X') (i : Ω →+* Ω')
    {F : Type} [AddCommGroup F] [Module Ω' F] (j : E →+ F) (hj : IsExtOver i j) :
    (L.pullLoc ξ' i j).IsVBOn
      {p' | p' ∈ ctrSet o x i ξ' ∧ ∃ l, InChart ξ' (fun l => i (b₀.det (z ∘ l))) l p'} r
      (Submodule.span Ω' (j '' (V : Set E))) := by sorry
