-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.trans_of_minima
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:31:17.551102+00:00
-- url     : https://prove2.me/submissions/765d6764-86ac-4a40-a103-8394ab0afd90

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
import Theorems.hex_ac.hex_86.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_tr_dualVec
import Theorems.hex_41.hex_e7.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_tr_traceDual
import Theorems.hex_e0.hex_27.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_tr_scale
import Theorems.hex_75.hex_4c.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_trans_of_stages
import Theorems.hex_4f.hex_8a.Thm_UpperTheory_Reformulated_B_PairedCharacterCondition_tr_scale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution (hT : PI.TransferenceMinima) {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V]
    [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [FiniteDimensional K V]
    {N2 : (K →+* ℂ) → V → ℝ} {dH : ℕ}
    (M : Submodule (𝓞 K) V) (hM : Submodule.span K (M : Set V) = ⊤) (Hm : Herm N2 dH) (hc : Hm.Conj)
    (Ctr : ℝ) (hC : ((finrank K V * finrank ℚ K : ℕ) : ℝ) < Ctr) : Trans M Hm Ctr :=
  trans_of_stages (tr_dualVec hT) tr_traceDual tr_scale M hM Hm hc Ctr hC
end Formalism.MainNotions.Gaps.SizeBoundsAlt
