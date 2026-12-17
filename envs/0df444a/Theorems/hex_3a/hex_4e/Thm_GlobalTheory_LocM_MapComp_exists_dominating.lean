-- Prove2me | Theorems.hex_3a.hex_4e.Thm_GlobalTheory_LocM_MapComp_exists_dominating
-- name    : GlobalTheory.LocM.MapComp.exists_dominating
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:31:57.746659+00:00
-- url     : https://prove2.me/theorems/3a4ea775-5734-590d-861d-ed2ca4a895ff
-- title:
--   Map Comp: exists dominating
-- statement:
--   The Map Comp construction uses the exists dominating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RingHomExtValuationSubring.lean#L318-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RingHomExtValuationSubring.lean#L318-L340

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

theorem GlobalTheory.LocM.MapComp.exists_dominating (hd : ∀ Z₁ Z₂ : Mdl Y i₀, LocM.Corr Z₁ Z₂ → ∃ Z', IsDiag Z₁ Z₂ Z') (n : ℕ)
    (Z : Fin (n + 1) → Mdl Y i₀) (hZ : ∀ a, (Z a).i = (Z 0).i ∧ (Z a).ty = (Z 0).ty) :
    ∃ Z' : Mdl Y i₀, Z'.i = (Z 0).i ∧ Z'.ty = (Z 0).ty ∧ ∀ a, ∃ f : Z'.X ⟶ (Z a).X, IsMap Z' (Z a) f := by sorry
