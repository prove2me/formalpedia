-- Prove2me | solution 1 for GlobalTheory.LocalHeart.mem_ring_of_ord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T22:56:37.569486+00:00
-- url     : https://prove2.me/submissions/349fd9d2-86f2-42dc-9f77-618641a12b77

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_54.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDomainTensorComplex
import Definitions.hex_32.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormaliseAtSmoothPoint
import Definitions.hex_38.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CountKernelNonzero
import Definitions.hex_0d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonDominatingVarietyPointNoTrBasis
import Definitions.hex_1a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFractionRingOfIsLocModel
import Definitions.hex_c6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFractionRingOfInjective
import Definitions.hex_93.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTrBasis
import Definitions.hex_4f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceWeightedOverPlace
import Definitions.hex_55.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AngehrnSiuNotKltAtSeveralPoints
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_FieldPair_Place_ord_nonneg_iff
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem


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
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.LocalHeart
namespace GlobalTheory.LocalHeart
theorem _root_.solution {K' : Type} [Field K'] {c : ℂ →+* K'} (V : Place c) {f : K'}
    (h : f ≠ 0 → V.ord f = 0) : f ∈ V.ring := by
  by_cases hf : f = 0
  · rw [hf]; exact V.ring.zero_mem
  · exact (V.ord_nonneg_iff hf).1 (h hf).ge
end GlobalTheory.LocalHeart
