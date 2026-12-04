-- Prove2me | solution 1 for GlobalTheory.ColNorms.CplCS.appOf_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:25:06.840425+00:00
-- url     : https://prove2.me/submissions/5e43fa2f-2bcc-4897-afba-1c3ee49f8684

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_a5.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoupledClassSumCauchySchwarz
import Theorems.hex_04.hex_03.Thm_GlobalTheory_ColNorms_CplCS_sq_sum_le
import Theorems.hex_2a.hex_b7.Thm_GlobalTheory_ColNorms_CplCS_sq_smul_le
import Theorems.hex_8b.hex_91.Thm_GlobalTheory_ColNorms_CplCS_ipAt_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.CplCS
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder Matrix
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace GlobalTheory.ColNorms.CplCS
theorem _root_.solution {S S' : GSD K} (A : ClsKer S S') (hS : S.Ok) (v : InfinitePlace K) {t h : ℝ} (hh : 0 ≤ h)
    (p' : PosAt S' v) (hc : (Nat.card S.Cl : ℝ) ≤ h) (hA : ∀ d d', OpLe S S' v (A.k d d') t) (φ : S.D → S.V) (d' : S'.D) :
    (S'.pairAt v (A.appOf hS S.outSec φ d') (A.appOf hS S.outSec φ d')).re ≤ h * (t * (S.ipAt hS v φ φ).re) := by
  letI := hS.fintypeCl
  have hc' : ((Finset.univ : Finset S.Cl).card : ℝ) ≤ h := by
    rwa [Finset.card_univ, ← Nat.card_eq_fintype_card]
  unfold ClsKer.appOf
  refine (sq_sum_le p' _ _ hc').trans (mul_le_mul_of_nonneg_left ?_ hh)
  rw [ipAt_re, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => (sq_smul_le p' _ _).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hA _ _ _) (by positivity)
end GlobalTheory.ColNorms.CplCS
