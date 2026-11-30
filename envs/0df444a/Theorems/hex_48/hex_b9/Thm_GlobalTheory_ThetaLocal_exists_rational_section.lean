-- Prove2me | Theorems.hex_48.hex_b9.Thm_GlobalTheory_ThetaLocal_exists_rational_section
-- name    : GlobalTheory.ThetaLocal.exists_rational_section
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:00:27.531892+00:00
-- url     : https://prove2.me/theorems/48b9d077-135b-4f16-9a20-11d8edb9e8a1
-- title:
--   Theta Local: exists rational section
-- statement:
--   The Theta Local construction uses the exists rational section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsLocalSectionNeZeroOnFibres.lean#L203-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsLocalSectionNeZeroOnFibres.lean#L203-L291

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_4f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RegularOfBoundedAtPadicAlgClPoints
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAddExtension
import Definitions.hex_9c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLineBundleOfNormOneGenerators
import Definitions.hex_6e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalSectionNeZeroOnFibres
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory
open GlobalTheory.ThetaLocal
open NormGlue

theorem GlobalTheory.ThetaLocal.exists_rational_section {C : Core} (T : C.Theta) (Om : Set C.G.toScheme) (ν) (hν : T.Norms Om ν)
    (M : LB C.G.toScheme) (w : LB.Iso (M.pull C.a) T.L.L) (D : M.ι → C.A.left.Opens) (hw : w.IsGen)
    (hD : ∀ i, (D i : Set C.A.left).Nonempty)
    (hn : ∀ (p : ℕ) [Fact p.Prime] (x : Sp (PadicAlgCl p) ⟶ C.A.left) (i : M.ι) (j : T.L.L.ι),
      IntAt C.a (M.U i) x → Set.range x ⊆ T.L.L.U j → Set.range x ⊆ D i →
      ‖valF x _ (w.s (j, fun _ => i)).val‖ * ν p x j = 1) :
    ∃ (E : M.ι → C.G.toScheme.Opens) (t : ∀ i, Γ(C.G.toScheme, E i)ˣ), (∀ i, E i ≤ M.U i) ∧
      (∀ i, (M.U i : Set C.G.toScheme).Nonempty → (E i : Set C.G.toScheme).Nonempty) ∧
      (∀ i k (Y : Scheme.{0}) (r : Y ⟶ C.G.toScheme) (y : Y), r y ∈ E i → r y ∈ E k →
        gm r y _ (t i) = gm r y _ (M.g i k) * gm r y _ (t k)) ∧
      ∀ (p : ℕ) [Fact p.Prime] (y : Sp (PadicAlgCl p) ⟶ C.Z), ∃ δ : ℝ, 0 < δ ∧
        ∀ (b : Sp (OO p) ⟶ C.G.toScheme) (i : M.ι), (gPt p ≫ b) ≫ C.GG.hom = y → b (cPt p) ∈ M.U i →
          Set.range (gPt p ≫ b) ⊆ E i →
          ‖valF (gPt p ≫ b) _ (t i).val‖ ≤ δ ∧ (b (cPt p) ∈ Om → ‖valF (gPt p ≫ b) _ (t i).val‖ = δ) := by sorry
