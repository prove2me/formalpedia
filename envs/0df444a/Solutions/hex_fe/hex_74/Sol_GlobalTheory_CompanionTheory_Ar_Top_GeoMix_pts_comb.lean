-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.GeoMix.pts_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:06:49.814255+00:00
-- url     : https://prove2.me/submissions/280d7e9a-e2c8-4597-98e3-fe725ef2f9e9

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_0b.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IntersectionSystemDegreeStatement
import Definitions.hex_fb.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArithIntersectionConstantMetricStatement
import Definitions.hex_43.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArithIntersectionMultilinearAllStatement
import Definitions.hex_dd.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LogIntegralMultilinear
import Theorems.hex_5a.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_Top_GeoMix_smooth_oneLine
import Theorems.hex_33.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_Top_GeoMix_smooth_comb
import Theorems.hex_05.hex_d4.Thm_GlobalTheory_CompanionTheory_Ar_Top_GeoMix_comb_extExp
import Theorems.hex_b3.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_Top_GeoMix_comb_lastExp
import Theorems.hex_c1.hex_3d.Thm_GlobalTheory_CompanionTheory_Ar_Top_GeoMix_pts_eq_II
import Theorems.hex_46.hex_a3.Thm_GlobalTheory_T_arith_intersection_multilinear_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.GeoMix
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Top.GeoMix
theorem _root_.solution (II : IntersectionSystem) (hII : IsFullIntersectionSystem II) (P : Ideal (MRing ι))
    {e : ℕ} {J : Type} [Fintype J] [DecidableEq J] (ℓ : J → HermLine ι) (n : Fin e → J → ℤ)
    (hP : IsArithVar P (e + 1)) (hℓ : ∀ j, IsSmoothHerm (ℓ j)) :
    ptsIntegral P (fun k z => Real.log ((combLine ℓ (n k)).h z)) (fun _ => 1) =
      ∑ w : Fin e → J, (∏ k, (n k (w k) : ℝ)) *
        ptsIntegral P (fun k z => Real.log ((ℓ (w k)).h z)) (fun _ => 1) := by
  have hext : ∀ o, IsSmoothHerm (extLine ℓ o) := by
    intro o
    cases o with
    | none => exact smooth_oneLine
    | some j => exact hℓ j
  let n' : Fin (e + 1) → Option J → ℤ :=
    Fin.snoc (α := fun _ => Option J → ℤ) (fun k => extExp (n k)) lastExp
  have hn'c : ∀ k : Fin e, n' k.castSucc = extExp (n k) := fun k => by simp [n']
  have hn'l : n' (Fin.last e) = lastExp := by simp [n']
  have hcomb : (Fin.snoc (fun k => combLine ℓ (n k)) (oneLine ι) : Fin (e + 1) → HermLine ι) =
      fun k => combLine (extLine ℓ) (n' k) := by
    funext k
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp [hn'l, comb_lastExp]
    · simp [hn'c, comb_extExp]
  rw [pts_eq_II II hII P _ hP (fun k => smooth_comb hℓ _), hcomb,
    GlobalTheory.T.arith_intersection_multilinear_all II hII K ι P (e + 1) (Option J) (extLine ℓ) n' hP hext]
  symm
  let E : (Fin e → J) → (Fin (e + 1) → Option J) := fun w =>
    Fin.snoc (α := fun _ => Option J) (fun k => some (w k)) none
  have hEc : ∀ (w : Fin e → J) (k : Fin e), E w k.castSucc = some (w k) := fun w k => by simp [E]
  have hEl : ∀ w : Fin e → J, E w (Fin.last e) = none := fun w => by simp [E]
  refine Finset.sum_of_injOn E ?_ ?_ ?_ ?_
  · intro w _ w' _ h
    funext k
    have := congrFun h k.castSucc
    rw [hEc, hEc] at this
    exact Option.some.inj this
  · intro w _
    exact Finset.mem_coe.2 (Finset.mem_univ _)
  · intro v _ hv
    have hzero : ∏ k, (n' k (v k) : ℝ) = 0 := by
      by_cases hl : v (Fin.last e) = none
      · by_cases hs : ∀ k : Fin e, (v k.castSucc).isSome
        · exfalso
          apply hv
          refine ⟨fun k => (v k.castSucc).get (hs k), Finset.mem_coe.2 (Finset.mem_univ _), ?_⟩
          funext k
          refine Fin.lastCases ?_ (fun k => ?_) k
          · rw [hEl, hl]
          · rw [hEc]
            simp
        · push_neg at hs
          obtain ⟨k, hk⟩ := hs
          have hk' : v k.castSucc = none := by simpa using hk
          refine Finset.prod_eq_zero (Finset.mem_univ k.castSucc) ?_
          rw [hk', hn'c]
          simp [extExp]
      · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hl
        refine Finset.prod_eq_zero (Finset.mem_univ (Fin.last e)) ?_
        rw [hj, hn'l]
        simp [lastExp]
    rw [hzero, zero_mul]
  · intro w _
    have hlines : (fun k => extLine ℓ (E w k)) =
        (Fin.snoc (fun k => ℓ (w k)) (oneLine ι) : Fin (e + 1) → HermLine ι) := by
      funext k
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simp [hEl, extLine]
      · simp [hEc, extLine]
    rw [hlines, ← pts_eq_II II hII P _ hP (fun k => hℓ _), Fin.prod_univ_castSucc]
    simp [hn'c, hn'l, hEc, hEl, extExp, lastExp]
end GlobalTheory.CompanionTheory.Ar.Top.GeoMix
