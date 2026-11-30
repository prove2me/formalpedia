-- Prove2me | solution 1 for PositivityTheory.Xgf.ultrametric_det_norm_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:23:30.735888+00:00
-- url     : https://prove2.me/submissions/26252812-064c-430a-94f3-940b70e9abe0

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_c9.hex_69.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_UltrametricNormProdSubLt
import Theorems.hex_a4.hex_fe.Thm_PositivityTheory_Xgf_norm_sign_smul
import Theorems.hex_e0.hex_cf.Thm_PositivityTheory_Xgf_ultrametric_norm_sum_lt
import Theorems.hex_98.hex_a6.Thm_PositivityTheory_Xgf_ultrametric_norm_prod_sub_lt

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
open PositivityTheory PositivityTheory.Xgf
namespace PositivityTheory.Xgf
theorem _root_.solution : ∀ (A : Type) [NormedField A] [IsUltrametricDist A] (I : Type) [Fintype I] [DecidableEq I] (M M' : Matrix I I A) (r : ℝ), 0 < r → (∀ a b, ‖M a b‖ ≤ r) → (∀ a b, ‖M' a b - M a b‖ < r) → ‖M.det‖ = r ^ Fintype.card I → ‖M'.det‖ = r ^ Fintype.card I := by
  intro A _ _ I _ _ M M' r hr hM hM' hdet
  have hM'b : ∀ a b, ‖M' a b‖ ≤ r := fun a b => by
    have := IsUltrametricDist.norm_add_le_max (M' a b - M a b) (M a b)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (hM' a b).le (hM a b))
  have hdiff : ‖M'.det - M.det‖ < r ^ Fintype.card I := by
    rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
    refine ultrametric_norm_sum_lt _ _ (pow_pos hr _) fun σ _ => ?_
    rw [← smul_sub, norm_sign_smul, ← Finset.card_univ]
    exact ultrametric_norm_prod_sub_lt _ _ _ hr (fun i _ => hM'b _ _) (fun i _ => hM _ _) fun i _ => hM' _ _
  have e : M'.det = M.det + (M'.det - M.det) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hdet]; exact hdiff.ne'), hdet]
  exact max_eq_left hdiff.le
end PositivityTheory.Xgf
