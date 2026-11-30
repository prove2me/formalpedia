-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatPolyB.hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:37:19.26647+00:00
-- url     : https://prove2.me/submissions/bf22219e-72fb-4895-afe6-6abc2b7385d4

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_e1.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedPolyLatticeHyp
import Theorems.hex_d4.hex_1b.Thm_GlobalTheory_CompanionTheory_LatPolyB_dvd_pow_of_ne_zero
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_CompanionTheory_LatPolyB_quotX_natCast
import Theorems.hex_2f.hex_55.Thm_GlobalTheory_CompanionTheory_LatPolyB_cpl
import Theorems.hex_bd.hex_54.Thm_GlobalTheory_CompanionTheory_LatPolyB_padic_poly_graded_smul_pow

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
open DividedPowers CrystallineSemistableComparison.Pb Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatPolyB
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.LatPolyB
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (m : ℕ), 1 ≤ m → Lat.Hyp ((Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℚ_[l]) ^ m})).comp (Polynomial.mapRingHom (PadicInt.Coe.ringHom (p := l)))) Polynomial.X l m := by
  intro l _ m hm
  have hl0 : (l : ℤ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  refine
    { one_le := hm
      nil := ?_
      gr := fun i hi a b h => padic_poly_graded_smul_pow l m i hi a b h
      dom := (quotX l).toMulEquiv.isDomain _
      val := fun x y => ?_
      dv := fun x hx => ?_
      l0 := ?_
      cpl := cpl l
      unit := fun n hn => ?_ }
  · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X]
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  · rcases ValuationRing.dvd_total (quotX l x) (quotX l y) with h | h
    · exact Or.inl ((map_dvd_iff (quotX l)).1 h)
    · exact Or.inr ((map_dvd_iff (quotX l)).1 h)
  · obtain ⟨n, hn⟩ := dvd_pow_of_ne_zero l (x := quotX l x) (by simpa using hx)
    refine ⟨n, (map_dvd_iff (quotX l)).1 ?_⟩
    simpa [quotX_natCast] using hn
  · intro h
    apply hl0
    have := congrArg (quotX l) h
    simpa [quotX_natCast] using this
  · have hn0 : (n : ℤ_[l]) ≠ 0 := Nat.cast_ne_zero.2 hn
    obtain ⟨k, u, hu⟩ := dvd_pow_of_ne_zero l hn0
    refine ⟨k, C u, ?_⟩
    have := congrArg (C : ℤ_[l] →+* ℤ_[l][X]) hu
    simpa using this.symm
end GlobalTheory.CompanionTheory.LatPolyB
