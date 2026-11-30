-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.comp_mem_of_isHomSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:19:31.589651+00:00
-- url     : https://prove2.me/submissions/5a67c216-20b1-4803-b02f-1906c3e59a92

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_49.hex_ea.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleGr
import Theorems.hex_57.hex_4a.Thm_Formalism_MainNotions_V_Pf_V2_Calc_comp_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open DirectSum
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
  (𝒜 : Deg k → Submodule B R) (F : GMod B R k) [Decomposition F.gr]
variable [GradedAlgebra 𝒜]
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution
    (hs : ∀ {d m : Deg k} {a : R} {x : F.M}, a ∈ 𝒜 d → x ∈ F.gr m → a • x ∈ F.gr (d + m))
    {N : Submodule R F.M} (hN : F.IsHomSub N) {x : F.M} (hx : x ∈ N) (m : Deg k) :
    (decompose F.gr x m : F.M) ∈ N := by
  have hx' : x ∈ Submodule.span R {x | x ∈ N ∧ ∃ m, x ∈ F.gr m} := hN.le hx
  clear hx
  induction hx' using Submodule.span_induction generalizing m with
  | mem x hx =>
    obtain ⟨hxN, n, hn⟩ := hx
    by_cases hnm : n = m
    · subst hnm; rw [decompose_of_mem_same F.gr hn]; exact hxN
    · rw [decompose_of_mem_ne F.gr hn hnm]; exact N.zero_mem
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [decompose_add, DirectSum.add_apply, Submodule.coe_add]
    exact N.add_mem (hx m) (hy m)
  | smul a x _ hx =>
    induction a using DirectSum.Decomposition.inductionOn 𝒜 generalizing m with
    | zero => simp
    | @homogeneous d a =>
      have := comp_smul 𝒜 F hs a.2 x (m - d)
      rw [add_sub_cancel] at this
      rw [this]
      exact N.smul_mem _ (hx _)
    | add a b ha hb =>
      simp only [add_smul, decompose_add, DirectSum.add_apply, Submodule.coe_add]
      exact N.add_mem (ha m) (hb m)
end Formalism.MainNotions.V.Pf.V2.Calc
