-- Prove2me | solution 1 for GlobalTheory.GraphLocal.MaxGen.ringHom_eq_of_trBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:47:46.622955+00:00
-- url     : https://prove2.me/submissions/c9cb784d-a211-4f06-a8e4-c58ab9244401

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_d6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToQMemMaximalIdealIff
import Definitions.hex_b6.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinOrdLeOrdAdd
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqZeroOfForallLTensorEqZero
import Definitions.hex_29.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GraphIdealLocalizationMaximalIdealEqSpan
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_fe.hex_4e.Thm_GlobalTheory_FieldPair_Place_ext
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair GlobalTheory.GraphLocal
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GraphLocal GlobalTheory.GraphLocal.MaxGen
namespace GlobalTheory.GraphLocal.MaxGen
theorem _root_.solution {F κ D ι : Type} [Field F] [Field κ] [CharZero κ] [Algebra F κ]
    [CommRing D] [IsLocalRing D] {z : ι → κ} (hz : IsTranscendenceBasis F z) (α β : κ →+* D)
    (hc : ∀ a, α (algebraMap F κ a) = β (algebraMap F κ a)) (hzz : ∀ i, α (z i) = β (z i))
    (hm : ∀ x, ¬ IsUnit (α x - β x)) : α = β := by
  let F₀ := IntermediateField.adjoin F (Set.range z)
  haveI : Algebra.IsAlgebraic F₀ κ := hz.isAlgebraic_field
  have hle : F₀ ≤ (RingHom.eqLocusField α β).toIntermediateField hc := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨i, rfl⟩
    exact hzz i
  have hcomp : α.comp (algebraMap F₀ κ) = β.comp (algebraMap F₀ κ) :=
    RingHom.ext fun a => hle a.2
  ext x
  have hsep : (minpoly F₀ x).Separable := Algebra.IsSeparable.isSeparable F₀ x
  have ev : ∀ (γ : κ →+* D) (f : Polynomial F₀),
      (f.map (γ.comp (algebraMap F₀ κ))).eval (γ x) = γ (Polynomial.aeval x f) := by
    intro γ f
    rw [Polynomial.eval_map, Polynomial.aeval_def, Polynomial.hom_eval₂]
  refine IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub
    (f := (minpoly F₀ x).map (α.comp (algebraMap F₀ κ))) ?_ ?_ (hm x) ?_
  · rw [ev, minpoly.aeval, map_zero]
  · rw [hcomp, ev, minpoly.aeval, map_zero]
  · rw [Polynomial.derivative_map, ev]
    exact (IsUnit.mk0 _ (hsep.aeval_derivative_ne_zero (minpoly.aeval F₀ x))).map α
end GlobalTheory.GraphLocal.MaxGen
