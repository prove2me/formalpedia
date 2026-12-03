-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LatFlag.flag_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T01:43:11.306033+00:00
-- url     : https://prove2.me/submissions/cd591e4e-8b3f-4c58-8296-36b9391d7c39

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_75.hex_35.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeOneStatement
import Definitions.hex_53.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalizationModelOverPlaceStatement
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Definitions.hex_1c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeTwo
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_29.hex_8e.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_ne_zero
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatFlag
namespace GlobalTheory.CompanionTheory.Ar.Num.LatFlag
theorem _root_.solution (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (K : Type) [Fintype K]
    (J : K → Type) (y : (Σ k, J k) → Ω) (O : Type) [CommRing O] [Algebra O Ω] (E : Type) [AddCommGroup E]
    [Module Ω E] (r : ℕ) (w : Module.Basis (Fin r) Ω E) (e : Fin r → Ωˣ) (x : Fin r → K → ℤ)
    (B : ChartBundle O (segreVec y) r E) (L : Lat ξ E) (c : (k : K) → J k) (hc : segreVec y c ≠ 0)
    (good : Cpt ξ → Prop) (f : Ω) (hf : f ∈ chartRing O (segreVec y) c)
    (hflag : IsFlagFrame y B (w.unitsSMul e) x) (hB : ∀ z ∈ B.lat c, ∀ q, good q → z ∈ L q)
    (hfr : ∀ q, good q → f ∈ regAt ξ q)
    (hgr : ∀ q, good q → ∀ i, (L.gr w i) q = Submodule.span (regAt ξ q) {(∏ k, y ⟨k, c k⟩ ^ x i k) * (e i : Ω)})
    (hpow : ∀ a : Ω, (∀ q, good q → a ∈ regAt ξ q) → ∃ n : ℕ, f ^ n * a ∈ chartRing O (segreVec y) c)
    (z : E) (hz : ∀ q, good q → z ∈ L q) : ∃ n : ℕ, f ^ n • z ∈ B.lat c := by
  have hyc : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => Finset.prod_ne_zero_iff.1 hc k (Finset.mem_univ k)
  have H : ∀ i : ℕ, i ≤ r → ∀ z : E, (∀ j : Fin r, i ≤ (j : ℕ) → (w.unitsSMul e).repr z j = 0) →
      (∀ q, good q → z ∈ L q) → ∃ n : ℕ, f ^ n • z ∈ B.lat c := by
    intro i
    induction i with
    | zero =>
      intro _ z h0 _
      have hz0 : z = 0 := by
        apply (w.unitsSMul e).repr.map_eq_zero_iff.1
        ext j
        simpa using h0 j (Nat.zero_le _)
      exact ⟨0, by simp [hz0, zero_mem]⟩
    | succ i ih =>
      intro hi z h0 hzL
      set v := w.unitsSMul e with hv
      let ii : Fin r := ⟨i, hi⟩
      obtain ⟨Y, hY⟩ : ∃ Y : Ω, Y = ∏ k, y ⟨k, c k⟩ ^ x ii k := ⟨_, rfl⟩
      have hY0 : Y ≠ 0 := by
        rw [hY]; exact Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hyc k)
      obtain ⟨s, hs⟩ : ∃ s : Ω, s = v.repr z ii := ⟨_, rfl⟩
      have hreg : ∀ q, good q → s / Y ∈ regAt ξ q := by
        intro q hq
        have hflagm : z - (s * (e ii : Ω)) • w ii ∈ flagStep Ω (⇑w) ii := by
          have hsum : z = ∑ j, v.repr z j • v j := (v.sum_repr z).symm
          have hz2 : z - (s * (e ii : Ω)) • w ii =
              ∑ j ∈ Finset.univ.erase ii, v.repr z j • v j := by
            conv_lhs => rw [hsum]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ii), ← hs, hv, Module.Basis.unitsSMul_apply]
            rw [Units.smul_def, smul_smul]
            abel
          rw [hz2]
          refine Submodule.sum_mem _ fun j hj => ?_
          by_cases hji : (i : ℕ) ≤ j
          · have hne : (j : ℕ) ≠ i := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
            rw [h0 j (by omega), zero_smul]
            exact zero_mem _
          · rw [hv, Module.Basis.unitsSMul_apply, Units.smul_def, smul_smul]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, (not_le.1 hji : (j : ℕ) < i), rfl⟩)
        have hmem : s * (e ii : Ω) ∈ (L.gr w ii) q :=
          Submodule.subset_span ⟨z, hzL q hq, hflagm⟩
        rw [hgr q hq ii, ← hY] at hmem
        obtain ⟨ρ, hρ⟩ := Submodule.mem_span_singleton.1 hmem
        have hρ' : (ρ : Ω) * (Y * (e ii : Ω)) = s * (e ii : Ω) := hρ
        have : s / Y = ρ := by
          have he := (e ii).ne_zero
          rw [div_eq_iff hY0]
          exact (mul_right_cancel₀ he (by rw [← hρ']; ring))
        rw [this]
        exact ρ.2
      obtain ⟨n, hn⟩ := hpow (s / Y) hreg
      have hdeg : f ^ n * s ∈ GroundTheory.Heights₂.Heights.NumbersDVR.degLat O y (x ii) c := by
        refine ⟨_, hn, ?_⟩
        rw [← hY]
        field_simp
      rw [← hflag.graded c hc ii] at hdeg
      obtain ⟨u, hu, hu0, hus⟩ := hdeg
      obtain ⟨n', hn'⟩ := ih (by omega) (f ^ n • z - u) (fun j hj => by
        rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply]
        by_cases hji : (j : ℕ) = i
        · have : j = ii := Fin.ext hji
          rw [this, hus, hs, smul_eq_mul, sub_self]
        · have hlt : ii < j := by
            show i < (j : ℕ)
            omega
          rw [h0 j (by omega), hu0 j hlt, smul_zero, sub_zero]) (fun q hq => by
        refine sub_mem ?_ (hB u hu q hq)
        exact (L q).smul_mem (⟨f ^ n, pow_mem (hfr q hq) n⟩ : regAt ξ q) (hzL q hq))
      refine ⟨n' + n, ?_⟩
      have e1 : f ^ (n' + n) • z = f ^ n' • (f ^ n • z - u) + f ^ n' • u := by
        rw [smul_sub, sub_add_cancel, smul_smul, pow_add]
      rw [e1]
      exact add_mem hn' (B.stable c _ (pow_mem hf n') u hu)
  exact H r le_rfl z (fun j hj => absurd j.2 (not_lt.2 hj)) hz
end GlobalTheory.CompanionTheory.Ar.Num.LatFlag
