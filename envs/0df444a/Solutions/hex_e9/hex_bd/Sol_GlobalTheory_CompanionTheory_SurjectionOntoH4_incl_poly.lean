-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.incl_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:32:02.193963+00:00
-- url     : https://prove2.me/submissions/aea05770-36c5-47ba-bd40-71ac2ac42b14

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_92.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CombinatorialCechAcyclic
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Theorems.hex_89.hex_aa.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_incl_mon

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
variable (n d : ℕ)
variable {n d}
variable (K : Type) [Field K]
variable {K}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4
theorem _root_.solution {S T : Finset (Fin d)} (h : S ⊆ T) (b : Bp K n d) :
    incl (cone_mono h) (poly n K S b) = poly n K T b := by
  have : (incl (cone_mono h)).comp (poly n K S) = poly n K T := by
    apply MvPolynomial.algHom_ext
    intro e
    simp only [AlgHom.comp_apply, poly_X, incl_mon]
  exact DFunLike.congr_fun this b
end GlobalTheory.CompanionTheory.SurjectionOntoH4
