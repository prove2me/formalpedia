-- Prove2me | solution 1 for GlobalTheory.KZ.FracGen.fracGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:27:28.315132+00:00
-- url     : https://prove2.me/submissions/690d2b19-ac95-445d-b256-a4e9e2339425

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_88.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVector
import Definitions.hex_bd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitIndexAddIntVector
import Definitions.hex_73.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerMemAdjoinJOfSlTwoIntInvariantStatement
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelInvarianceImpliesCongruenceStatement
import Definitions.hex_25.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalCongruenceFunctionMemAdjoinJSiegelUnits
import Theorems.hex_31.hex_be.Thm_GlobalTheory_KZ_FracGen_eq_top_of_fix
import Theorems.hex_cf.hex_4b.Thm_GlobalTheory_KZ_FracGen_rhoF_apply
import Theorems.hex_46.hex_a4.Thm_GlobalTheory_KZ_FracGen_finite_range
import Theorems.hex_6c.hex_70.Thm_GlobalTheory_KZ_FracGen_sl_neg_one
import Theorems.hex_19.hex_01.Thm_GlobalTheory_KZ_FracGen_siegel_inv
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_5f.hex_e5.Thm_GlobalTheory_T_modularTower_mem_adjoin_j_of_slTwoInt_invariant
import Theorems.hex_58.hex_b3.Thm_GlobalTheory_T_siegel_invariance_implies_congruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.FracGen
namespace GlobalTheory.KZ.FracGen
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : GlobalTheory.KZ.Tower Ω ε), (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) → ∀ (M c : ℕ), 0 < M → 1 < c → Nat.Coprime c 6 → c ≡ 1 [MOD M] → ∀ f : X.K, Inv X (CongruenceSubgroup.Gamma M) f → f ∈ IntermediateField.adjoin Ω ({X.jK} ∪ {g | ∃ a b : ℤ, ¬ ((M : ℤ) ∣ a ∧ (M : ℤ) ∣ b) ∧ g = siegel X c ![(a : ℚ) / M, (b : ℚ) / M]}) := by
  intro Ω _ _ _ ε X hj M c hM hc hc6 hcM f hf
  set L := IntermediateField.adjoin Ω
    ({X.jK} ∪ {g | ∃ a b : ℤ, ¬ ((M : ℤ) ∣ a ∧ (M : ℤ) ∣ b) ∧ g = siegel X c ![(a : ℚ) / M, (b : ℚ) / M]}) with hLdef
  let Lsub : Subfield (FM X M) := L.toSubfield.comap (algebraMap (FM X M) X.K)
  haveI := finite_range X M hM
  have hL : FixedPoints.subfield (rhoF X M).range (FM X M) ≤ Lsub := by
    intro x hx
    have hinv : ∀ γ : SL(2, ℤ), X.sl (ofSL γ) x = x := by
      intro γ
      have h1 := hx ⟨rhoF X M γ⁻¹, ⟨γ⁻¹, rfl⟩⟩
      have h2 := congrArg Subtype.val h1
      have h3 : ((rhoF X M γ⁻¹ x : FM X M) : X.K) = X.sl (ofSL γ⁻¹⁻¹) x := rhoF_apply X M γ⁻¹ x
      rw [inv_inv] at h3
      rw [← h3]
      exact h2
    have hj' := GlobalTheory.T.modularTower_mem_adjoin_j_of_slTwoInt_invariant ε X hj (x : X.K) hinv
    show (algebraMap (FM X M) X.K x) ∈ L
    exact IntermediateField.adjoin.mono Ω _ _ Set.subset_union_left hj'
  have hfix : ∀ g : (rhoF X M).range, (∀ x ∈ Lsub, g • x = x) → ∀ x : FM X M, g • x = x := by
    rintro ⟨σ, γ, rfl⟩ hg x
    have hs : ∀ a b : ℤ, ¬ ((M : ℤ) ∣ a ∧ (M : ℤ) ∣ b) →
        X.sl (ofSL γ⁻¹) (siegel X c ![(a : ℚ) / M, (b : ℚ) / M]) = siegel X c ![(a : ℚ) / M, (b : ℚ) / M] := by
      intro a b hab
      have hmem : siegel X c ![(a : ℚ) / M, (b : ℚ) / M] ∈ FM X M :=
        (mem_FM X M _).2 (siegel_inv X M c hM hc hc6 hcM a b hab)
      have hin : (⟨_, hmem⟩ : FM X M) ∈ Lsub := by
        show (siegel X c ![(a : ℚ) / M, (b : ℚ) / M]) ∈ L
        exact IntermediateField.subset_adjoin Ω _ (Or.inr ⟨a, b, hab, rfl⟩)
      have := congrArg Subtype.val (hg _ hin)
      exact this
    rcases GlobalTheory.T.siegel_invariance_implies_congruence ε X M c γ⁻¹ hM hc hc6 hcM hs with h | h
    · apply Subtype.ext
      show X.sl (ofSL γ⁻¹) x = x
      exact (mem_FM X M x).1 x.2 _ h
    · apply Subtype.ext
      show X.sl (ofSL γ⁻¹) x = x
      have e : γ⁻¹ = -γ⁻¹ * -1 := by simp
      rw [e, map_mul, X.sl_mul, (mem_FM X M x).1 x.2 _ h, sl_neg_one]
  have key := eq_top_of_fix (rhoF X M).range Lsub hL hfix
  have hx : (⟨f, (mem_FM X M f).2 hf⟩ : FM X M) ∈ Lsub := key ▸ Subfield.mem_top _
  exact hx
end GlobalTheory.KZ.FracGen
