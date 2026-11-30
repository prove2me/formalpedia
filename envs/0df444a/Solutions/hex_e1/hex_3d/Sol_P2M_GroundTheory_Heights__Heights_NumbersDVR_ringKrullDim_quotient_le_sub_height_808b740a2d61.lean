-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_ringKrullDim_quotient_le_sub_height_808b740a2d61
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:57:06.384668+00:00
-- url     : https://prove2.me/submissions/890c0541-a07f-4256-aa4b-f4263128c652

import Mathlib
import Definitions.hex_ba.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsComponentDim
import Definitions.hex_f6.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CycDim
import Definitions.hex_cf.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSuppAB
import Definitions.hex_22.hex_ea.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_WithBotEqOfLeOfAddOneLe
import Definitions.hex_3d.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PComponentDim
import Theorems.hex_9e.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_height_add_height_map_le
import Theorems.hex_45.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_le_natSub_of_add_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
universe u
variable {σ : Type*} [Finite σ]
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution {A : Type*} [CommRing A] [IsNoetherianRing A]
    [FiniteRingKrullDim A] (P : Ideal A) [P.IsPrime] (N h : ℕ)
    (hmax : ∀ m : Ideal A, m.IsMaximal → m.height ≤ N) (hP : P.height = h) :
    ringKrullDim (A ⧸ P) ≤ ((N - h : ℕ) : WithBot ℕ∞) := by
  refine (ringKrullDim_le_iff_isMaximal_height_le _).mpr fun M hM => ?_
  have hc : (M.comap (Ideal.Quotient.mk P)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have : (M.comap (Ideal.Quotient.mk P)).IsPrime := hc.isPrime
  have hPle : P ≤ M.comap (Ideal.Quotient.mk P) := fun x hx => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact M.zero_mem
  have e : (M.comap (Ideal.Quotient.mk P)).map (Ideal.Quotient.mk P) = M :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective M
  have h2 := DimF.height_add_height_map_le (q := P) (M := M.comap (Ideal.Quotient.mk P)) hPle
  rw [e, hP] at h2
  have h3 := DimF.le_natSub_of_add_le (h2.trans (hmax _ hc))
  calc (M.height : WithBot ℕ∞) ≤ (((N - h : ℕ) : ℕ∞) : WithBot ℕ∞) := WithBot.coe_le_coe.mpr h3
    _ = ((N - h : ℕ) : WithBot ℕ∞) := WithBot.coe_natCast _
end GroundTheory.Heights₂.Heights.NumbersDVR
