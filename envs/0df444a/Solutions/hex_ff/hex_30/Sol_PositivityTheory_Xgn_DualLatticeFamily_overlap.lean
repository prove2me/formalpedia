-- Prove2me | solution 1 for PositivityTheory.Xgn.DualLatticeFamily.overlap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:24:42.161168+00:00
-- url     : https://prove2.me/submissions/ff426e8c-b95a-4387-b1b5-a9bca4963fa2

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_b2.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AffineHilbertIdealSheafOfQuotientIdealTop
import Definitions.hex_57.hex_e0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_DualLatticeFamily
import Theorems.hex_97.hex_5c.Thm_PositivityTheory_Xgn_DualLatticeFamily_mem_dotDual
import Theorems.hex_1e.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_Num_Reflexive_exists_uniform_denominator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.DualLatticeFamily
namespace PositivityTheory.Xgn.DualLatticeFamily
theorem _root_.solution {O Ω : Type} [CommRing O] [Field Ω] [Algebra O Ω] {T : Type} (x : T → Ω) {r : ℕ}
    (i j : T) (hi : x i ≠ 0) (hj : x j ≠ 0) (Li Lj : AddSubgroup (Fin r → Ω))
    (hov : ∀ e ∈ Lj, ∃ m : ℕ, (x j / x i) ^ m • e ∈ Li) (hL : LocFree (chartRing O x j) r Lj)
    (w : Fin r → Ω) (hw : w ∈ GlobalTheory.CompanionTheory.Ar.Num.dotDual (chartRing O x i) Li) :
    ∃ m : ℕ, (x i / x j) ^ m • w ∈ GlobalTheory.CompanionTheory.Ar.Num.dotDual (chartRing O x j) Lj := by
  rw [mem_dotDual] at hw
  have hdiv : x i / x j ∈ chartRing O x j := ReciprocityTheory.ChartRestriction.G.Geo.div_mem_chartRing x j i
  obtain ⟨m, hm⟩ := GlobalTheory.CompanionTheory.Ar.Num.Reflexive.exists_uniform_denominator (chartRing O x j) r Lj hL
    (x i / x j) hdiv ((dotB Ω r).flip w) fun e he => by
      obtain ⟨m, hm⟩ := hov e he
      have h1 := hw _ hm
      rw [smul_dotProduct, smul_eq_mul] at h1
      obtain ⟨m', hm'⟩ : ∃ m' : ℕ, (x i / x j) ^ m' * ((x j / x i) ^ m * (e ⬝ᵥ w)) ∈ chartRing O x j :=
        ReciprocityTheory.ChartRestriction.G.Geo.exists_pow_mul_mem_chartRing x i j hi h1
      have hone : (x i / x j) ^ m * (x j / x i) ^ m = 1 := by
        rw [← mul_pow, div_mul_div_comm, _root_.mul_comm (x i), div_self (mul_ne_zero hj hi), one_pow]
      have h2 := mul_mem (pow_mem hdiv m) hm'
      have h3 : (x i / x j) ^ m * ((x i / x j) ^ m' * ((x j / x i) ^ m * (e ⬝ᵥ w))) =
          (x i / x j) ^ m' * (e ⬝ᵥ w) := by
        calc _ = (x i / x j) ^ m' * (e ⬝ᵥ w) * ((x i / x j) ^ m * (x j / x i) ^ m) := by ring
          _ = _ := by rw [hone, _root_.mul_one]
      rw [h3] at h2
      exact ⟨m', h2⟩
  refine ⟨m, (mem_dotDual _ _ _).2 fun l hl => ?_⟩
  rw [dotProduct_smul, smul_eq_mul]
  exact hm l hl
end PositivityTheory.Xgn.DualLatticeFamily
