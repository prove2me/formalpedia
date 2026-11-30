-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.eq_zero_of_multidegreeProj_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:00:50.021698+00:00
-- url     : https://prove2.me/submissions/5b88fcdf-102f-48a5-a1ff-1456d49ff98d

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_78.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_FormalSeriesConditionsB1ToB4
import Definitions.hex_7e.hex_42.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IsotypicSumInfStandardWordsOutsideEqBot
import Theorems.hex_3d.hex_96.Thm_Formalism_MainNotions_G_ColumnFamilies_coeff_multidegreeProj_of_multidegree_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
variable {K : Type*} [Field K] {ι : Type*} {r : ℕ}
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (H : MvPolynomial (ι × Fin r) K) (h : ∀ d, polProj K d H = 0) : H = 0 := by
  ext m
  rw [← coeff_multidegreeProj_of_multidegree_eq (fun i => multideg m i) H m (fun i => rfl), h, coeff_zero]
end Formalism.MainNotions.G.ColumnFamilies
