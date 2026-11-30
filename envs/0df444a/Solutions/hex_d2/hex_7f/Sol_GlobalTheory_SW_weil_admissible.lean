-- Prove2me | solution 1 for GlobalTheory.SW.weil_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:46:13.828932+00:00
-- url     : https://prove2.me/submissions/51ad974d-08b1-4a13-abb1-44a52635b583

import Mathlib
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_1e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UnitaryActHalfSpaceStatement
import Definitions.hex_f5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianWeilActionUnitaryGroupTestFunctionsStatement
import Definitions.hex_6e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianWeilActionCommPositiveUnitaryGroupStatement
import Definitions.hex_0d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianHeisenbergOperatorLawsStatement
import Definitions.hex_25.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionLevelSupNormUniformInLatticeStatement
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionLevelSupNormUniformInLattice
import Definitions.hex_8b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdmissibleLatticeFamilyHermitianWeilAction
import Theorems.hex_de.hex_8a.Thm_GlobalTheory_SW_WeilAdm_isSB_add
import Theorems.hex_b3.hex_7f.Thm_GlobalTheory_SW_WeilAdm_colsIn_transfer
import Theorems.hex_53.hex_83.Thm_GlobalTheory_SW_WeilAdm_rho_apply
import Theorems.hex_04.hex_57.Thm_GlobalTheory_SW_WeilAdm_mem_sub
import Theorems.hex_79.hex_a4.Thm_GlobalTheory_SW_WeilAdm_sum_rho_mul
import Theorems.hex_7a.hex_4d.Thm_GlobalTheory_SW_WeilAdm_levelL_sum
import Theorems.hex_25.hex_b5.Thm_GlobalTheory_SW_WeilAdm_eq_of_agree
import Theorems.hex_dd.hex_24.Thm_GlobalTheory_SW_WeilAdm_intM_mul
import Theorems.hex_19.hex_49.Thm_GlobalTheory_SW_WeilAdm_intM_J
import Theorems.hex_20.hex_2b.Thm_GlobalTheory_SW_WeilAdm_intM_nat
import Theorems.hex_7a.hex_06.Thm_GlobalTheory_SW_Base_isIntegral_cc
import Theorems.hex_b9.hex_ac.Thm_GlobalTheory_SW_Base_mem_stdL
import Theorems.hex_a9.hex_dd.Thm_GlobalTheory_SW_Model_mem_stdL
import Theorems.hex_3c.hex_7e.Thm_GlobalTheory_SW_WeilLevel_cc_mul
import Theorems.hex_e2.hex_f3.Thm_GlobalTheory_SW_WeilLevel_cc_nat
import Theorems.hex_df.hex_94.Thm_GlobalTheory_SW_WeilLevel_levelL_mul
import Theorems.hex_14.hex_e9.Thm_GlobalTheory_SW_WeilLevel_relIndex_nsmul
import Theorems.hex_a1.hex_11.Thm_GlobalTheory_SW_isSB_zero
import Theorems.hex_48.hex_9b.Thm_GlobalTheory_T_hermitianHeisenbergOperator_laws
import Theorems.hex_ff.hex_01.Thm_GlobalTheory_T_hermitianWeilAction_comm_positiveUnitaryGroup
import Theorems.hex_40.hex_a5.Thm_GlobalTheory_T_hermitianWeilAction_unitaryGroup_testFunctions
import Theorems.hex_11.hex_cf.Thm_GlobalTheory_T_unitary_act_halfSpace_alt
import Theorems.hex_7d.hex_c4.Thm_GlobalTheory_T_weil_action_level_supNorm_uniform_in_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory.SW Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (cc herm)
open scoped ComplexConjugate ComplexOrder Real
open GlobalTheory GlobalTheory.SW
open WeilAdm WeilLevel Base
namespace GlobalTheory.SW
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Ψ : Finset (E →+* ℂ)), IsType Ψ → ∀ (n N : ℕ), Even n → ∀ c R : ℕ, 0 < c → ∃ R' : ℕ, ∀ (M : ℕ) (φ : Fam E n N), admitted M R φ → ∀ γ ∈ UU E N, Den c γ → admitted M R' (fun Λ => weil Ψ γ (φ Λ)) := by
  classical
  intro E _ _ _ Ψ hΨ n N hn c R hc
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · exact ⟨1, fun M φ h => (lt_irrefl _ h.pos.2).elim⟩
  obtain ⟨R₀, C, hR₀, hlev⟩ := GlobalTheory.T.weil_action_level_supNorm_uniform_in_lattice E Ψ hΨ n N hn c R hc hR
  have hD : 0 < (NumberField.discr E).natAbs := Int.natAbs_pos.2 (NumberField.discr_ne_zero E)
  set D := (NumberField.discr E).natAbs with hDdef
  refine ⟨c * D * (2 * (R₀ * R)), fun M φ hφ γ hγ hden => ?_⟩
  have l0 : ∀ Λ ∈ Vset E n M, LevelL Λ R (φ Λ) := fun Λ hΛ => ⟨hφ.supp Λ hΛ, hφ.per Λ hΛ⟩
  have sb : ∀ Λ ∈ Vset E n M, IsSB (φ Λ) := fun Λ hΛ => (hlev M Λ hΛ γ hγ hden _ (l0 Λ hΛ)).1
  have l1 : ∀ Λ ∈ Vset E n M, LevelL Λ (R₀ * R) (φ Λ) := fun Λ hΛ => levelL_mul (l0 Λ hΛ) _
  have l2 : ∀ Λ ∈ Vset E n M, LevelL Λ (R₀ * R) (weil Ψ γ (φ Λ)) := fun Λ hΛ => by
    rw [mul_comm]; exact levelL_mul (hlev M Λ hΛ γ hγ hden _ (l0 Λ hΛ)).2.1 _
  have up : ∀ (Λ : Lt E n) (f : Matrix (Fin n) (Fin N) E → ℂ), LevelL Λ (R₀ * R) f →
      LevelL Λ (c * D * (2 * (R₀ * R))) f := fun Λ f hf => by
    rw [← mul_assoc]; exact levelL_mul hf _
  refine ⟨⟨hφ.pos.1, by positivity⟩, fun h hh Λ hΛ Λ' hΛ' hm x => ?_,
    fun Λ hΛ => (up Λ _ (l2 Λ hΛ)).1, fun Λ hΛ => (up Λ _ (l2 Λ hΛ)).2, ?_⟩
  · have e : φ Λ = fun x => φ Λ' (h * x) := funext fun x => (hφ.equiv h hh Λ hΛ Λ' hΛ' hm x).symm
    change weil Ψ γ (φ Λ') (h * x) = weil Ψ γ (φ Λ) x
    rw [e]
    exact (congrFun ((GlobalTheory.T.hermitianWeilAction_comm_positiveUnitaryGroup E Ψ hΨ n N hn h hh.1 _ (sb Λ' hΛ')).2.1 γ hγ) x).symm
  rintro Λ hΛ Λ' hΛ' ⟨s, hs0, hsM, h1, h2⟩ x hx hx'
  have hs : s.Coprime (c * D * (2 * (R₀ * R))) := Nat.Coprime.coprime_mul_right_right hsM
  have hsc : s.Coprime c := hs.of_dvd_right ⟨D * (2 * (R₀ * R)), by ring⟩
  have hag : Agree (R * M) Λ Λ' :=
    ⟨s, hs0, hsM.of_dvd_right ⟨c * D * (2 * R₀), by ring⟩, h1, h2⟩
  obtain ⟨t, ht0, -, ht, -⟩ := hΛ'.2.2
  haveI : Fintype (Quo Λ' N s) := by
    have := (relIndex_nsmul (cols Λ' N) ht0 (fun X hX k i => (mem_stdL _).1 (ht _ (hX i)) k) hs0).1
    haveI : Finite (Quo Λ' N s) := Nat.finite_of_card_ne_zero this
    exact Fintype.ofFinite _
  set κ : ℂ := ∑ q : Quo Λ' N s, if ColsIn Λ q.out.1.toCols₁ then 1 else 0 with hκ
  have hκ0 : κ ≠ 0 := by
    rw [hκ, Finset.sum_boole, Nat.cast_ne_zero, Finset.card_ne_zero]
    refine ⟨((0 : cols Λ' N) : Quo Λ' N s), Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a => ?_⟩⟩
    obtain ⟨y, hy, e⟩ := (mem_sub _).1 (QuotientAddGroup.eq_iff_sub_mem.1
      (QuotientAddGroup.out_eq' ((0 : cols Λ' N) : Quo Λ' N s)))
    rw [sub_zero] at e
    rw [← e]
    exact h2 _ (hy (Sum.inl a))
  have val : ∀ f : Matrix (Fin n) (Fin N) E → ℂ, LevelL Λ (R₀ * R) f → ∀ y,
      ColsIn Λ (((c * D * (2 * (R₀ * R)) : ℕ) : E) • y) →
      ColsIn Λ' (((c * D * (2 * (R₀ * R)) : ℕ) : E) • y) →
      (∑ q : Quo Λ' N s, rho (R₀ * R) q.out.1 f) y = κ * f y := fun f hf y hy hy' => by
    rw [Finset.sum_apply, hκ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => rho_apply hΛ'.2.1 hs h1 h2 hf q.out.2 hy hy'
  have main : ∑ q : Quo Λ' N s, rho (R₀ * R) q.out.1 (φ Λ) = κ • φ Λ' := by
    refine eq_of_agree hs h2 ?_ ?_ fun y hy hy' => ?_
    · rw [mul_assoc]; exact levelL_mul (levelL_sum hΛ.2.1 hΛ'.2.1 h2 (l1 Λ hΛ)) c
    · have := up _ _ (l1 Λ' hΛ')
      exact ⟨fun y hy => this.1 y (right_ne_zero_of_mul hy),
        fun y z hz => congrArg (κ * ·) (this.2 y z hz)⟩
    · rw [val _ (l1 Λ hΛ) y hy hy', Pi.smul_apply, smul_eq_mul]
      congr 1
      have e : c * D * (2 * (R₀ * R)) = c * D * (2 * R₀) * R := by ring
      rw [e] at hs hy hy'
      by_cases hR1 : ColsIn Λ ((R : E) • y)
      · exact hφ.loc Λ hΛ Λ' hΛ' hag y hR1 (colsIn_transfer hs h1 hR1 hy')
      · rw [not_not.1 fun h => hR1 (hφ.supp Λ hΛ y h),
          not_not.1 fun h => hR1 (colsIn_transfer hs h2 (hφ.supp Λ' hΛ' y h) hy)]
  obtain ⟨hdet, -, -, hinv, -⟩ := (GlobalTheory.T.unitary_act_halfSpace_alt E Ψ N γ hγ).1
  have hden' : IntM ((c : E) • γ⁻¹) := by
    have e : (c : E) • γ⁻¹ = -(Matrix.J (Fin N) E * ccT ((c : E) • γ) * Matrix.J (Fin N) E) := by
      have : ccT ((c : E) • γ) = (c : E) • ccT γ := by
        ext i j; simp [ccT, cc_mul, cc_nat]
      rw [hinv, this, Matrix.mul_smul, Matrix.smul_mul, smul_neg]
    rw [e]
    exact fun i j => (intM_mul (intM_mul intM_J fun i j => isIntegral_cc (hden j i)) intM_J i j).neg
  have hscc : s.Coprime (c * c) := Nat.Coprime.mul_right hsc hsc
  have s1 := sum_rho_mul hΛ.2.1 hΛ'.2.1 hs0 hscc h2 (l1 Λ hΛ) hden hden' (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_nonsing_inv _ hdet, Nat.cast_mul])
  have s2 := sum_rho_mul hΛ.2.1 hΛ'.2.1 hs0 hscc h2 (l2 Λ hΛ) (intM_nat c) (intM_nat c) (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one, Nat.cast_mul])
  have term : ∀ X : Matrix (Fin n) (Fin N ⊕ Fin N) E, IsSB (rho (R₀ * R) (X * ((c : E) • γ)) (φ Λ)) ∧
      weil Ψ γ (rho (R₀ * R) (X * ((c : E) • γ)) (φ Λ)) =
        rho (R₀ * R) (X * ((c : E) • (1 : M2 E N))) (weil Ψ γ (φ Λ)) := fun X => by
    obtain ⟨a1, -, a2⟩ := GlobalTheory.T.hermitianHeisenbergOperator_laws E Ψ hΨ n N hn
      (((2 * (R₀ * R) : ℕ) : E) • (X * ((c : E) • γ)).toCols₁)
      (((2 * (R₀ * R) : ℕ) : E) • (X * ((c : E) • γ)).toCols₂) _ (sb Λ hΛ)
    refine ⟨a1, (a2 γ hγ).trans ?_⟩
    have h4 : ∀ Y : Matrix (Fin n) (Fin N ⊕ Fin N) E,
        Matrix.fromCols (((2 * (R₀ * R) : ℕ) : E) • Y.toCols₁)
          (((2 * (R₀ * R) : ℕ) : E) • Y.toCols₂) = ((2 * (R₀ * R) : ℕ) : E) • Y := fun Y => by
      ext k (j | j) <;> rfl
    rw [h4, Matrix.smul_mul, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_nonsing_inv _ hdet]
    rfl
  have wsum : ∀ (u : Finset (Quo Λ' N s)) (f : Quo Λ' N s → Matrix (Fin n) (Fin N) E → ℂ),
      (∀ q, IsSB (f q)) → IsSB (∑ q ∈ u, f q) ∧
        weil Ψ γ (∑ q ∈ u, f q) = ∑ q ∈ u, weil Ψ γ (f q) := fun u f hf => by
    induction u using Finset.induction_on with
    | empty =>
      have := (GlobalTheory.T.hermitianWeilAction_unitaryGroup_testFunctions E Ψ hΨ n N hn γ hγ 0 isSB_zero).2.2.2.2.1 0
      rw [zero_smul, zero_smul] at this
      exact ⟨isSB_zero, this⟩
    | insert q u hq ih =>
      rw [Finset.sum_insert hq, Finset.sum_insert hq, ← ih.2]
      exact ⟨isSB_add (hf q) ih.1, ((GlobalTheory.T.hermitianWeilAction_unitaryGroup_testFunctions E Ψ hΨ n N hn γ hγ _ (hf q)).2.2.2.1 _ ih.1).2⟩
  have fin := (wsum Finset.univ _ fun q => (term q.out.1).1).2
  simp only [fun X => (term X).2] at fin
  rw [s1, s2, main, (GlobalTheory.T.hermitianWeilAction_unitaryGroup_testFunctions E Ψ hΨ n N hn γ hγ _ (sb Λ' hΛ')).2.2.2.2.1 κ] at fin
  have fin2 := congrFun fin x
  rw [val _ (l2 Λ hΛ) x hx hx', Pi.smul_apply, smul_eq_mul] at fin2
  exact (mul_left_cancel₀ hκ0 fin2).symm
end GlobalTheory.SW
