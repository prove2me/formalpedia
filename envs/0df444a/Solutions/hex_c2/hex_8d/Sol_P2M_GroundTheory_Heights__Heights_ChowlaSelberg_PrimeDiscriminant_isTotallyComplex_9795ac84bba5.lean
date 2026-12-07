-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PrimeDiscriminant_isTotallyComplex_9795ac84bba5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:09:31.015606+00:00
-- url     : https://prove2.me/submissions/eb2ab533-62e8-48f2-924f-fb12d6a30233

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_38.hex_91.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityHom
import Definitions.hex_df.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PeriodLatticeIdeal
import Theorems.hex_be.hex_46.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PrimeDiscriminant_nrComplexPlaces_eq_one_0dfd212ed187

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField Module GroundTheory.Global GroundTheory.Global.Elliptic GroundTheory.Arith.Abelian WeierstrassCurve
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
namespace PrimeDiscriminant
theorem _root_.solution (S : PrimeDiscriminant K) : IsTotallyComplex K := by
  rw [← nrRealPlaces_eq_zero_iff]
  have h1 := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [Algebra.IsQuadraticExtension.finrank_eq_two ℚ K, S.nrComplexPlaces_eq_one] at h1
  omega
end PrimeDiscriminant
end GroundTheory.Heights₂.Heights.ChowlaSelberg
