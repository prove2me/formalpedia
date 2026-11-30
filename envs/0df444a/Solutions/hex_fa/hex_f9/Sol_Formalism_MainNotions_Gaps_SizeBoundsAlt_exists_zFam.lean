-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.exists_zFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:01:18.667144+00:00
-- url     : https://prove2.me/submissions/0ffdfd12-578f-4a53-9137-3b7674a52fbc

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
import Theorems.hex_7a.hex_e7.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_zPoly_cf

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
open Module
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution (X : PJ D B P j) (ka wL w0 : WeightFamilies.Wt D j) (a0 : ℕ) (hwt : wtIter wadd wL w0 a0 = ka) {N ρ : ℕ}
    (w : Fin N → B.Cusp j wL) (hw : ∀ k, w k ∈ B.Mlat j wL) (th : Fin ρ → B.Cusp j w0)
    (hth : ∀ k, th k ∈ B.Mlat j w0) (al : Fin ρ → Fin (WeightFamilies.dimY D j) → ℕ) (hal : ∀ k, ∑ i, al k i = a0) :
    ∃ z : Fin ρ → ((Fin (WeightFamilies.dimY D j + 1) × Fin N) →₀ ℕ) →₀ B.Cusp j ka,
      (∀ k β, X.inc ka (z k β) = (zPoly X w (al k) (th k)).coeff β) ∧ ∀ k β, z k β ∈ B.Mlat j ka := by
  subst hwt
  have h : ∀ k, ∃ zk : ((Fin (WeightFamilies.dimY D j + 1) × Fin N) →₀ ℕ) →₀ B.Cusp j (wtIter wadd wL w0 a0),
      (∀ β, X.inc _ (zk β) = (zPoly X w (al k) (th k)).coeff β) ∧ ∀ β, zk β ∈ B.Mlat j _ := by
    intro k
    have := zPoly_cf X w hw (al k) (th k) (hth k)
    rwa [hal k] at this
  choose z hz1 hz2 using h
  exact ⟨z, hz1, hz2⟩
end Formalism.MainNotions.Gaps.SizeBoundsAlt
