-- Prove2me | solution 1 for GlobalTheory.GraphLocal.MaxGen.ord_pos_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:48:52.786513+00:00
-- url     : https://prove2.me/submissions/aa6a23f0-3cdf-409f-b260-f514088d405c

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_d6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToQMemMaximalIdealIff
import Definitions.hex_b6.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinOrdLeOrdAdd
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqZeroOfForallLTensorEqZero
import Definitions.hex_29.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GraphIdealLocalizationMaximalIdealEqSpan
import Theorems.hex_fe.hex_4e.Thm_GlobalTheory_FieldPair_Place_ext
import Theorems.hex_91.hex_14.Thm_GlobalTheory_FieldPair_Place_ord_eq_zero
import Theorems.hex_40.hex_e4.Thm_GlobalTheory_FieldPair_Place_ord_eq_zero_iff
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_FieldPair_Place_ord_nonneg_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
variable {K κ' : Type} [Field K] [Field κ'] [Algebra ℂ K] [Algebra ℂ κ']
namespace GlobalTheory.GraphLocal.MaxGen
theorem _root_.solution (E : Place (algebraMap ℂ K)) (e : E.ring) (he : (e : K) ≠ 0) :
    0 < E.ord e ↔ e ∈ IsLocalRing.maximalIdeal E.ring := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  refine ⟨fun h hu => h.ne' (E.ord_eq_zero hu), fun h => ?_⟩
  refine lt_of_le_of_ne ((E.ord_nonneg_iff he).2 e.2) fun h0 => h ?_
  exact IsUnit.of_mul_eq_one ⟨_, ((E.ord_eq_zero_iff he).1 h0.symm).2⟩
    (Subtype.ext (mul_inv_cancel₀ he))
end GlobalTheory.GraphLocal.MaxGen
