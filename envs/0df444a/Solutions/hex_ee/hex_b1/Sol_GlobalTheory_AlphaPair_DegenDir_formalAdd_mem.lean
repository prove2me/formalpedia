-- Prove2me | solution 1 for GlobalTheory.AlphaPair.DegenDir.formalAdd_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:39:31.243513+00:00
-- url     : https://prove2.me/submissions/14567570-ab58-4dee-93ce-5f5541cd82fe

import Mathlib
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_01.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AddPCvOfAddMod
import Definitions.hex_34.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvalPowerSeriesEqOneOfTwoAxesStatement
import Definitions.hex_64.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvPFirstOrderOfEqOne
import Definitions.hex_e3.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NotNondegenerateOfDegenerateSeriesDirection
import Theorems.hex_24.hex_3e.Thm_GlobalTheory_AlphaPair_DegenDir_pair_mem
import Theorems.hex_58.hex_8f.Thm_GlobalTheory_evBasic_nEval_sub_coeff_mem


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.AlphaPair GlobalTheory.AlphaPair.DegenDir
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {d : ℕ}
namespace GlobalTheory.AlphaPair.DegenDir
theorem _root_.solution {F : Fin d → PS R 2 d} (hF : ∀ j, MvPowerSeries.constantCoeff (F j) = 0) {I : Ideal A}
    (hI : ∀ x ∈ I, IsNilpotent x) {a b : Fin d → A} (ha : ∀ j, a j ∈ I) (hb : ∀ j, b j ∈ I) (j : Fin d) :
    addP F a b j ∈ I := by
  have := evBasic_nEval_sub_coeff_mem (F j) (fun q : Fin 2 × Fin d => ![a, b] q.1 q.2)
    (fun q => hI _ (pair_mem ha hb q))
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hF, map_zero, sub_zero] at this
  exact (Ideal.span_le.2 (by rintro _ ⟨q, rfl⟩; exact pair_mem ha hb q) : Ideal.span _ ≤ I) this
end GlobalTheory.AlphaPair.DegenDir
