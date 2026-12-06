-- Prove2me | solution 1 for PositivityTheory.Xgf.Diag.unimod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:39:50.672383+00:00
-- url     : https://prove2.me/submissions/60388906-a888-4585-9aa4-50a5ad10bf5b

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_39.hex_08.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PointShiftStOfPlaceShiftSt
import Definitions.hex_d3.hex_e5.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsUnitValueSkewHermitian
import Theorems.hex_f0.hex_d8.Thm_PositivityTheory_Xgf_Aniso_hf_expand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.Diag
open PositivityTheory.Xgf.Aniso
variable {R : Type} [CommRing R] [StarRing R]
namespace PositivityTheory.Xgf.Diag
theorem _root_.solution {I : Type} [Fintype I] [DecidableEq I] (G : Matrix I I R) (x : I → R) (hu : IsUnit (hf G x x)) :
    ∀ M : Ideal R, M.IsMaximal → ∃ i, x i ∉ M := by
  intro M hM
  by_contra h
  push_neg at h
  have hmem : hf G x x ∈ M := by
    rw [hf_expand]
    exact Ideal.sum_mem _ fun i _ => Ideal.sum_mem _ fun j _ => M.mul_mem_right _ (M.mul_mem_right _ (h i))
  exact hM.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu)
end PositivityTheory.Xgf.Diag
