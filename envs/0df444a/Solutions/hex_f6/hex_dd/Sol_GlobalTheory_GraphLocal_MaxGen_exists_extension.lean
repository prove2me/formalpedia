-- Prove2me | solution 1 for GlobalTheory.GraphLocal.MaxGen.exists_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:48:47.917949+00:00
-- url     : https://prove2.me/submissions/f3c228d2-3355-48d3-937f-6af594d07463

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_d6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToQMemMaximalIdealIff
import Definitions.hex_b6.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinOrdLeOrdAdd
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqZeroOfForallLTensorEqZero
import Definitions.hex_29.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GraphIdealLocalizationMaximalIdealEqSpan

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
theorem _root_.solution {R κ k' : Type} [CommRing R] [Field κ] [Field k'] (π : R →+* κ)
    (r : R →+* k') (hker : ∀ a, π a = 0 ↔ r a = 0)
    (hfr : ∀ f : κ, ∃ a b : R, π b ≠ 0 ∧ f * π b = π a) :
    ∃ ι : κ →+* k', ∀ a, ι (π a) = r a := by
  letI : Algebra (R ⧸ RingHom.ker π) κ := (RingHom.kerLift π).toAlgebra
  haveI : FaithfulSMul (R ⧸ RingHom.ker π) κ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective π)
  haveI : IsFractionRing (R ⧸ RingHom.ker π) κ := by
    refine IsFractionRing.of_field _ _ fun f => ?_
    obtain ⟨a, b, hb, e⟩ := hfr f
    exact ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ b, (eq_div_iff hb).2 e⟩
  let g : R ⧸ RingHom.ker π →+* k' := Ideal.Quotient.lift _ r fun a ha => (hker a).1 ha
  have hg : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).2 fun a ha => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hker a).2 ha)
  exact ⟨IsFractionRing.lift hg, fun a => IsFractionRing.lift_algebraMap hg (Ideal.Quotient.mk _ a)⟩
end GlobalTheory.GraphLocal.MaxGen
