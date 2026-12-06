-- Prove2me | solution 1 for PositivityTheory.AutomorphicGaloisHodgeTate.Div.CochLie.laurent_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:43:30.852093+00:00
-- url     : https://prove2.me/submissions/a1093eaa-0206-40bf-9095-1ef2ac7ac892

import Definitions.hex_07.hex_cc.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_CocharacterLieDivisors_CocharacterLieAlgebra_StCochar
import Definitions.hex_7d.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_CocharacterLieDivisors_CocharacterLieAlgebra_PCocharToLie
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.Div PositivityTheory.AutomorphicGaloisHodgeTate.Div.CochLie
namespace PositivityTheory.AutomorphicGaloisHodgeTate.Div.CochLie
theorem _root_.solution {K : Type} [Field K] [Infinite K] (L : LaurentPolynomial K)
    (h : ∀ u : Kˣ, LaurentPolynomial.eval₂ (RingHom.id K) u L = 0) : L = 0 := by
  obtain ⟨m, p, hp⟩ := LaurentPolynomial.exists_T_pow L
  have hp0 : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.finite_singleton (0 : K)).infinite_compl
    intro t ht
    have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
    have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 t ht0)) hp
    rw [LaurentPolynomial.eval₂_toLaurent, map_mul, h (Units.mk0 t ht0), zero_mul] at h1
    exact h1
  rw [hp0, map_zero] at hp
  exact (LaurentPolynomial.isUnit_T (m : ℤ)).mul_left_eq_zero.mp hp.symm
end PositivityTheory.AutomorphicGaloisHodgeTate.Div.CochLie
