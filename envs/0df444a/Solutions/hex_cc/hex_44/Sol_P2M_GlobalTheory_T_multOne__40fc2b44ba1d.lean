-- Prove2me | solution 1 for P2M_GlobalTheory_T_multOne__40fc2b44ba1d
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:25:31.526105+00:00
-- url     : https://prove2.me/submissions/afa68430-2cac-4f4d-b3ec-dbea6c4e18e7

import Mathlib
import Definitions.hex_16.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityOneAlt
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_04.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityOneStatement
import Theorems.hex_74.hex_44.Thm_GlobalTheory_BlockReps_casK_hw
import Theorems.hex_d8.hex_62.Thm_GlobalTheory_BlockReps_gen_irred
import Theorems.hex_20.hex_ff.Thm_GlobalTheory_BlockReps_gen_le
import Theorems.hex_0c.hex_8d.Thm_GlobalTheory_BlockReps_hw_dominant
import Theorems.hex_d5.hex_5f.Thm_GlobalTheory_BlockReps_hw_unique
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_BlockReps_mem_gen
import Theorems.hex_80.hex_7e.Thm_GlobalTheory_BlockReps_posC_ne
import Theorems.hex_92.hex_e4.Thm_GlobalTheory_BlockReps_shift
import Theorems.hex_c0.hex_23.Thm_GlobalTheory_BlockReps_stable_gen
import Theorems.hex_fb.hex_e9.Thm_GlobalTheory_BlockReps_stable_inf
import Theorems.hex_66.hex_42.Thm_GlobalTheory_BlockReps_stable_ker
import Theorems.hex_92.hex_5b.Thm_GlobalTheory_SteepMult_CasDom_casK_form
import Theorems.hex_63.hex_bb.Thm_GlobalTheory_SteepMult_CasDom_formT_herm
import Theorems.hex_fd.hex_d0.Thm_GlobalTheory_SteepMult_CasDom_formT_nonneg
import Theorems.hex_86.hex_0b.Thm_GlobalTheory_SteepMult_CasDom_position_cas
import Theorems.hex_50.hex_22.Thm_GlobalTheory_SteepMult_CasDom_position_section
import Theorems.hex_db.hex_e3.Thm_GlobalTheory_SteepMult_CasDom_tAct_split
import Theorems.hex_da.hex_8c.Thm_GlobalTheory_SteepMult_Equivariance_mul_prod_ofFn
import Theorems.hex_c3.hex_e6.Thm_GlobalTheory_SteepMult_Equivariance_sum_update_swap
import Theorems.hex_63.hex_84.Thm_GlobalTheory_SteepMult_adP_Eab_diag
import Theorems.hex_e2.hex_02.Thm_GlobalTheory_SteepMult_formT_apply
import Theorems.hex_d9.hex_85.Thm_GlobalTheory_SteepMult_kpart_of_isKC
import Theorems.hex_d3.hex_e5.Thm_GlobalTheory_SteepMult_phiN_apply
import Theorems.hex_39.hex_04.Thm_GlobalTheory_SteepMult_restrAct_apply
import Theorems.hex_8f.hex_32.Thm_GlobalTheory_SteepMult_tAct_apply
import Theorems.hex_f8.hex_30.Thm_GlobalTheory_T_block_casimir_eq_real_casimir
import Theorems.hex_35.hex_1d.Thm_GlobalTheory_T_casimir_lower_bound_on_stable_subspace
import Theorems.hex_ad.hex_1f.Thm_GlobalTheory_T_filtration_stable_and_increasing
import Theorems.hex_9f.hex_d1.Thm_GlobalTheory_T_filtration_step_from_section_kernel
import Theorems.hex_2f.hex_4e.Thm_GlobalTheory_T_generated_module_filtration_exhaustive
import Theorems.hex_e7.hex_1c.Thm_GlobalTheory_T_generated_submodule_highest_weight_structure
import Theorems.hex_98.hex_66.Thm_GlobalTheory_T_isUnitary_tAct_formT_of_isUnitary
import Theorems.hex_7c.hex_05.Thm_GlobalTheory_T_tensor_action_is_lie_action
import Theorems.hex_91.hex_0e.Thm_GlobalTheory_T_tensor_action_weight_decomposition
import Theorems.hex_10.hex_86.Thm_GlobalTheory_TensorHW_exists_dual
import Theorems.hex_45.hex_6c.Thm_GlobalTheory_TensorHW_isKC_Eab
import Theorems.hex_5e.hex_82.Thm_GlobalTheory_TensorHW_kc_ind
import Theorems.hex_64.hex_24.Thm_GlobalTheory_TensorHW_ker_bot
import Theorems.hex_a4.hex_6b.Thm_GlobalTheory_TensorHW_mem_hw
import Theorems.hex_71.hex_9d.Thm_GlobalTheory_TensorHW_same_of_pos
import Theorems.hex_00.hex_86.Thm_GlobalTheory_TensorHW_same_refl
import Theorems.hex_9a.hex_fd.Thm_GlobalTheory_UnitaryTrick_hasModel_char
import Theorems.hex_d7.hex_1d.Thm_GlobalTheory_UnitaryTrick_kron_mulVec
import Theorems.hex_1d.hex_e3.Thm_GlobalTheory_UnitaryTrick_lastIx_eq
import Theorems.hex_0b.hex_00.Thm_GlobalTheory_UnitaryTrick_lastIx_pos
import Theorems.hex_c6.hex_ce.Thm_GlobalTheory_UnitaryTrick_position_conjTranspose
import Theorems.hex_08.hex_83.Thm_GlobalTheory_UnitaryTrick_position_lie
import Theorems.hex_3f.hex_96.Thm_GlobalTheory_UnitaryTrick_position_wedge
import Theorems.hex_7b.hex_72.Thm_GlobalTheory_UnitaryTrick_wedge_ne_zero
import Theorems.hex_b5.hex_0d.Thm_P2M_GlobalTheory_SteepMult_CasDom_same_symm__a5d3bdf26f01
import Theorems.hex_96.hex_b2.Thm_P2M_GlobalTheory_SteepMult_CasDom_sum4__ebb0c17b52aa
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
noncomputable section
namespace GlobalTheory.SteepMult.CasDom
variable {R S : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
lemma casK_pt (k : ℕ) {actW : Mat R S →ₗ[ℂ] Module.End ℂ W} {B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}
    (hU : IsUnitary actW B) (Ψ : (Fin k → NC R S) → W) :
    formT k B Ψ (fun g => GlobalTheory.BlockReps.casK actW (Ψ g)) = ∑ a, ∑ b, (if sameBlock a b then
      formT k B (fun g => actW (Eab b a) (Ψ g)) (fun g => actW (Eab b a) (Ψ g)) else 0) := by
  simp only [formT_apply, GlobalTheory.BlockReps.casK, LinearMap.sum_apply, Module.End.mul_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : sameBlock a b
  · simp only [GlobalTheory.BlockReps.unitK, if_pos h, if_pos (same_symm' h)]
    exact Finset.sum_congr rfl fun g _ => (hU.2.2 b a (same_symm' h) _ _).symm
  · simp [GlobalTheory.BlockReps.unitK, h]
end GlobalTheory.SteepMult.CasDom
end
end
section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
noncomputable section
namespace GlobalTheory.SteepMult.CasDom
variable {R S : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
lemma diff_eq (k : ℕ) {actW : Mat R S →ₗ[ℂ] Module.End ℂ W} {B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}
    (hU : IsUnitary actW B) (Ψ : (Fin k → NC R S) → W) :
    (formT k B Ψ (GlobalTheory.BlockReps.casK (tAct k actW) Ψ)).re - (formT k B Ψ (fun g => GlobalTheory.BlockReps.casK actW (Ψ g))).re =
      ∑ a, ∑ b, (if sameBlock a b then
        (formT k B ((∑ i, factorOp k i (Eab b a)) Ψ) ((∑ i, factorOp k i (Eab b a)) Ψ)).re +
        2 * (formT k B ((∑ i, factorOp k i (Eab b a)) Ψ) (fun g => actW (Eab b a) (Ψ g))).re else 0) := by
  rw [casK_form k hU, casK_pt k hU, Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : sameBlock a b
  · simp only [if_pos h, tAct_split, map_add, LinearMap.add_apply, Complex.add_re]
    rw [formT_herm k hU ((∑ i, factorOp k i (Eab b a)) Ψ) (fun g => actW (Eab b a) (Ψ g))]
    ring
  · simp [h]
end GlobalTheory.SteepMult.CasDom
end
end
section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
noncomputable section
namespace GlobalTheory.SteepMult.CasDom
variable {R S : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
lemma bracket_eq {actW : Mat R S →ₗ[ℂ] Module.End ℂ W} {B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}
    (hU : IsUnitary actW B) (x : (Fin 1 → NC R S) → W) :
    (formT 1 B x (GlobalTheory.BlockReps.casK (tAct 1 actW) x)).re - ((R + S : ℕ) : ℝ) * (formT 1 B x x).re -
        (formT 1 B x (fun h => GlobalTheory.BlockReps.casK actW (x h))).re =
      ∑ a, ∑ b, (if sameBlock a b then
        2 * (formT 1 B (factorOp 1 0 (Eab b a) x) (fun h => actW (Eab b a) (x h))).re else 0) := by
  have h2 : ∑ a, ∑ b, (if sameBlock a b then
      (formT 1 B (factorOp 1 0 (Eab b a) x) (factorOp 1 0 (Eab b a) x)).re else 0) =
      ((R + S : ℕ) : ℝ) * (formT 1 B x x).re := by
    have := congrArg Complex.re (position_cas B x)
    simpa [Complex.re_sum, apply_ite Complex.re] using this
  have h1 := diff_eq 1 hU x
  simp only [Fin.sum_univ_one] at h1
  rw [sub_right_comm, h1, ← h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> ring
end GlobalTheory.SteepMult.CasDom
end
end
section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
noncomputable section
namespace GlobalTheory.SteepMult.CasDom
variable {R S : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
theorem casDom (R S k : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] (actW : Mat R S →ₗ[ℂ] Module.End ℂ W)
    (B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (hU : IsUnitary actW B) (Ψ : (Fin k → NC R S) → W) :
    ∑ i, ∑ g, ((formT 1 B (section1 Ψ i g) (GlobalTheory.BlockReps.casK (tAct 1 actW) (section1 Ψ i g))).re -
        ((R + S : ℕ) : ℝ) * (formT 1 B (section1 Ψ i g) (section1 Ψ i g)).re -
        (formT 1 B (section1 Ψ i g) (fun h => GlobalTheory.BlockReps.casK actW (section1 Ψ i g h))).re) ≤
      (Fintype.card (NC R S) : ℝ) * ((formT k B Ψ (GlobalTheory.BlockReps.casK (tAct k actW) Ψ)).re -
        (formT k B Ψ (fun g => GlobalTheory.BlockReps.casK actW (Ψ g))).re) := by
  have hL : ∑ i, ∑ g, ((formT 1 B (section1 Ψ i g) (GlobalTheory.BlockReps.casK (tAct 1 actW) (section1 Ψ i g))).re -
        ((R + S : ℕ) : ℝ) * (formT 1 B (section1 Ψ i g) (section1 Ψ i g)).re -
        (formT 1 B (section1 Ψ i g) (fun h => GlobalTheory.BlockReps.casK actW (section1 Ψ i g h))).re) =
      (Fintype.card (NC R S) : ℝ) * ∑ a, ∑ b, (if sameBlock a b then
        2 * (formT k B ((∑ i, factorOp k i (Eab b a)) Ψ) (fun g => actW (Eab b a) (Ψ g))).re else 0) := by
    simp only [bracket_eq hU]
    rw [sum4', Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : sameBlock a b
    · simp only [if_pos h]
      have e : ∑ i, ∑ g, formT 1 B (factorOp 1 0 (Eab b a) (section1 Ψ i g))
            (fun h => actW (Eab b a) (section1 Ψ i g h)) =
          ((Fintype.card (NC R S) : ℝ) : ℂ) *
            formT k B ((∑ i, factorOp k i (Eab b a)) Ψ) (fun g => actW (Eab b a) (Ψ g)) := by
        simp only [position_section, ← Finset.mul_sum, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
        push_cast
        rfl
      have e2 := congrArg Complex.re e
      rw [Complex.re_ofReal_mul, Complex.re_sum] at e2
      simp only [Complex.re_sum] at e2
      simp only [← Finset.mul_sum, e2]
      ring
    · simp [h]
  rw [hL, diff_eq k hU Ψ]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_) (Nat.cast_nonneg _)
  split_ifs
  · linarith [formT_nonneg k hU ((∑ i, factorOp k i (Eab b a)) Ψ)]
  · exact le_rfl
end GlobalTheory.SteepMult.CasDom
end
end
section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.casimir_section_sum_identity : ∀ (R S k : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] (actW : Mat R S →ₗ[ℂ] Module.End ℂ W)
    (B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ), IsUnitary actW B → ∀ Ψ : (Fin k → NC R S) → W,
    ∑ i, ∑ g, ((formT 1 B (section1 Ψ i g) (GlobalTheory.BlockReps.casK (tAct 1 actW) (section1 Ψ i g))).re -
        ((R + S : ℕ) : ℝ) * (formT 1 B (section1 Ψ i g) (section1 Ψ i g)).re -
        (formT 1 B (section1 Ψ i g) (fun h => GlobalTheory.BlockReps.casK actW (section1 Ψ i g h))).re) ≤
      (Fintype.card (NC R S) : ℝ) * ((formT k B Ψ (GlobalTheory.BlockReps.casK (tAct k actW) Ψ)).re -
        (formT k B Ψ (fun g => GlobalTheory.BlockReps.casK actW (Ψ g))).re) := by
  first | exact @GlobalTheory.SteepMult.CasDom.casDom | exact GlobalTheory.SteepMult.CasDom.casDom | (intros; apply GlobalTheory.SteepMult.CasDom.casDom <;> assumption)
end
section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
namespace GlobalTheory.SteepMult
theorem hw_lift_orth : ∀ (R S : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (actW : Mat R S →ₗ[ℂ] Module.End ℂ W) (B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (act : Mat R S →ₗ[ℂ] Module.End ℂ V) (φ : W →ₗ[ℂ] V) (F : Submodule ℂ V) (Λ : Ix R S → ℚ) (w : V),
    IsUnitary actW B → KStable act F → (∀ Z, IsKC Z → ∀ x, φ (actW Z x) = act Z (φ x)) →
    w ∈ LinearMap.range φ ⊔ F → w ∈ hwSub act Λ → w ∉ F →
    ∃ Ψ ∈ (F.comap φ).orthogonalBilin B, Ψ ≠ 0 ∧ Ψ ∈ hwSub actW Λ := by
  intro R S W _ _ _ actW B V _ _ act φ F Λ w hU hF hφ hw hhw hwF
  obtain ⟨_hherm, hpos, hadj⟩ := hU
  set K := F.comap φ with hK
  have hKst : ∀ Z, IsKC Z → ∀ x ∈ K, actW Z x ∈ K := by
    intro Z hZ x hx
    simp only [hK, Submodule.mem_comap] at hx ⊢
    rw [hφ Z hZ]; exact hF Z hZ _ hx
  have hperp : ∀ y, y ∈ K.orthogonalBilin B ↔ ∀ v ∈ K, B v y = 0 := fun y => Iff.rfl
  have hsame_symm : ∀ a b : Ix R S, sameBlock a b → sameBlock b a := by
    intro a b; cases a <;> cases b <;> simp [sameBlock]
  have hsame_refl : ∀ a : Ix R S, sameBlock a a := by
    intro a; cases a <;> simp [sameBlock]
  have hpos_same : ∀ a b : Ix R S, posC a b → sameBlock a b := by
    intro a b; cases a <;> cases b <;> simp [posC, sameBlock]
  have hKC_E : ∀ a b : Ix R S, sameBlock a b → IsKC (Eab a b) := by
    intro a b hab c d hcd
    simp only [Eab, Matrix.single_apply]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; exact absurd hab hcd
    · rfl
  have hperpE : ∀ a b, sameBlock a b → ∀ y ∈ K.orthogonalBilin B, actW (Eab a b) y ∈ K.orthogonalBilin B := by
    intro a b hab y hy
    rw [hperp] at hy ⊢
    intro v hv
    rw [← hadj b a (hsame_symm a b hab) v y]
    exact hy _ (hKst _ (hKC_E b a (hsame_symm a b hab)) v hv)
  have hdisj : ∀ y ∈ K, y ∈ K.orthogonalBilin B → y = 0 := by
    intro y h1 h2
    by_contra hne
    have := hpos y hne
    rw [(hperp y).1 h2 y h1] at this; simp at this
  have hdec : ∀ x, ∃ κ ∈ K, x - κ ∈ K.orthogonalBilin B := by
    intro x
    let b := Module.finBasis ℂ K
    let G : W →ₗ[ℂ] (Fin (Module.finrank ℂ K) → ℂ) := LinearMap.pi fun i => B (b i : W)
    have key : ∀ y, G y = 0 → ∀ v ∈ K, B v y = 0 := by
      intro y hy v hv
      have h1 : (B.flip y) ∘ₛₗ K.subtype = 0 := b.ext fun i => by simpa [G] using congrFun hy i
      simpa using LinearMap.congr_fun h1 ⟨v, hv⟩
    have hinj : Function.Injective (G ∘ₗ K.subtype) := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      exact Subtype.ext (hdisj z z.2 ((hperp z).2 (key z hz)))
    have hsurj : Function.Surjective (G ∘ₗ K.subtype) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj
    obtain ⟨z, hz⟩ := hsurj (G x)
    refine ⟨z, z.2, (hperp _).2 (key _ ?_)⟩
    rw [map_sub, ← hz]; simp
  obtain ⟨y, hy, f, hf, rfl⟩ := Submodule.mem_sup.1 hw
  obtain ⟨x, rfl⟩ := hy
  obtain ⟨κ, hκ, hΨ⟩ := hdec x
  have hκF : φ κ ∈ F := hκ
  have hfκ : f + φ κ ∈ F := F.add_mem hf hκF
  have hφΨ : φ (x - κ) = (φ x + f) - (f + φ κ) := by rw [map_sub]; abel
  have gen : ∀ (Z : Mat R S) (c : ℂ), IsKC Z → act Z (φ x + f) = c • (φ x + f) →
      actW Z (x - κ) - c • (x - κ) ∈ K.orthogonalBilin B → actW Z (x - κ) - c • (x - κ) = 0 := by
    intro Z c hZ hw' hperpZ
    refine hdisj _ ?_ hperpZ
    show φ (actW Z (x - κ) - c • (x - κ)) ∈ F
    rw [map_sub, map_smul, hφ Z hZ, hφΨ, map_sub, hw', smul_sub]
    have : c • (φ x + f) - act Z (f + φ κ) - (c • (φ x + f) - c • (f + φ κ))
        = c • (f + φ κ) - act Z (f + φ κ) := by abel
    rw [this]
    exact F.sub_mem (F.smul_mem _ hfκ) (hF Z hZ _ hfκ)
  refine ⟨x - κ, hΨ, ?_, ?_⟩
  · intro h0
    apply hwF
    rw [sub_eq_zero.1 h0]; exact F.add_mem hκF hf
  · simp only [hwSub, wtSub, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hhw ⊢
    obtain ⟨hwt, hkill⟩ := hhw
    refine ⟨fun a => ?_, fun a b hab => ?_⟩
    · have e := gen (Eab a a) ((Λ a : ℚ) : ℂ) (hKC_E a a (hsame_refl a)) (hwt a)
        (Submodule.sub_mem _ (hperpE a a (hsame_refl a) _ hΨ) (Submodule.smul_mem _ _ hΨ))
      exact sub_eq_zero.1 e
    · have e := gen (Eab a b) 0 (hKC_E a b (hpos_same a b hab)) (by rw [hkill a b hab, zero_smul])
        (Submodule.sub_mem _ (hperpE a b (hpos_same a b hab) _ hΨ) (Submodule.smul_mem _ _ hΨ))
      simpa using e
end GlobalTheory.SteepMult
end
section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_highestWeight_orthogonal_comap_of_mem_range_sup : ∀ (R S : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (actW : Mat R S →ₗ[ℂ] Module.End ℂ W) (B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (act : Mat R S →ₗ[ℂ] Module.End ℂ V) (φ : W →ₗ[ℂ] V) (F : Submodule ℂ V) (Λ : Ix R S → ℚ) (w : V),
    IsUnitary actW B → KStable act F → (∀ Z, IsKC Z → ∀ x, φ (actW Z x) = act Z (φ x)) →
    w ∈ LinearMap.range φ ⊔ F → w ∈ hwSub act Λ → w ∉ F →
    ∃ Ψ ∈ (F.comap φ).orthogonalBilin B, Ψ ≠ 0 ∧ Ψ ∈ hwSub actW Λ := by
  first | exact @GlobalTheory.SteepMult.hw_lift_orth | exact GlobalTheory.SteepMult.hw_lift_orth | (intros; apply GlobalTheory.SteepMult.hw_lift_orth <;> assumption)
end
section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
namespace GlobalTheory.SteepMult.Equivariance
variable {R S : ℕ}
lemma bracket_eNC {Z : Mat R S} (hZ : IsKC Z) (x : NC R S) :
    Z * eNC x - eNC x * Z = ∑ y, adP Z y x • eNC y := by
  obtain ⟨⟨a, b⟩, hab⟩ := x
  ext c d
  have hab' : ¬ sameBlock a b := hab
  have hl : (Z * eNC ⟨(a, b), hab⟩ - eNC ⟨(a, b), hab⟩ * Z) c d =
      Z c a * (if d = b then 1 else 0) - (if c = a then 1 else 0) * Z b d := by
    simp only [eNC, Eab, Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply]
    congr 1
    · by_cases h : d = b
      · subst h; simp
      · simp [h, Ne.symm h]
    · by_cases h : c = a
      · subst h; simp
      · simp [h, Ne.symm h]
  rw [hl, Matrix.sum_apply]
  by_cases hcd : sameBlock c d
  · rw [Finset.sum_eq_zero]
    · have h1 : Z c a * (if d = b then 1 else 0) = 0 := by
        by_cases h : d = b
        · subst h
          rw [hZ c a, zero_mul]
          clear hl hab
          rcases a with a | a <;> rcases c with c | c <;> rcases d with d | d <;> simp_all [sameBlock]
        · simp [h]
      have h2 : (if c = a then 1 else 0) * Z b d = 0 := by
        by_cases h : c = a
        · subst h
          rw [hZ b d, mul_zero]
          clear h1 hl hab
          rcases b with b | b <;> rcases c with c | c <;> rcases d with d | d <;> simp_all [sameBlock]
        · simp [h]
      rw [h1, h2, sub_zero]
    · rintro ⟨⟨u, v⟩, huv⟩ _
      have : ¬ (u = c ∧ v = d) := by
        rintro ⟨rfl, rfl⟩
        exact huv hcd
      simp [eNC, Eab, Matrix.single_apply, this]
  · rw [Finset.sum_eq_single (⟨(c, d), hcd⟩ : NC R S)]
    · simp [eNC, Eab, adP]
    · rintro ⟨⟨u, v⟩, huv⟩ _ hne
      have : ¬ (u = c ∧ v = d) := by
        rintro ⟨rfl, rfl⟩
        exact hne rfl
      simp [eNC, Eab, Matrix.single_apply, this]
    · simp
end GlobalTheory.SteepMult.Equivariance
end
section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
namespace GlobalTheory.SteepMult.Equivariance
variable {R S : ℕ}
theorem phiN_tAct : ∀ (R S : ℕ) (M : GKMod R S) (N : Submodule ℂ M.V) (hN : KStable M.act N) (k : ℕ) (Z : Mat R S),
    IsKC Z → ∀ Ψ : (Fin k → NC R S) → N,
      phiN M.act N k (tAct k (restrAct M.act N hN) Z Ψ) = M.act Z (phiN M.act N k Ψ) := by
  intro R S M N hN k Z hZ Ψ
  have h : ∀ x : NC R S, M.act Z * M.act (eNC x) =
      M.act (eNC x) * M.act Z + ∑ y, adP Z y x • M.act (eNC y) := by
    intro x
    have h1 := M.lie Z (eNC x)
    rw [bracket_eNC hZ, map_sum] at h1
    simp only [map_smul] at h1
    rw [h1]; abel
  have hw : ∀ (g : Fin k → NC R S) (v : M.V), M.act Z (word M.act g v) = word M.act g (M.act Z v) +
      ∑ i, ∑ y, adP Z y (g i) • word M.act (Function.update g i y) v := by
    intro g v
    have := congrArg (fun T : Module.End ℂ M.V => T v)
      (mul_prod_ofFn (fun x => M.act (eNC x)) (M.act Z) (adP Z) h k g)
    simpa [word, LinearMap.sum_apply] using this
  simp only [phiN_apply, tAct_apply, map_sum, hw, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul,
    restrAct_apply, kpart_of_isKC hZ, map_add, map_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact sum_update_swap i (fun g g' y x => adP Z y x • word M.act g (Ψ g' : M.V))
end GlobalTheory.SteepMult.Equivariance
end
section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.filtration_map_equivariant : ∀ (R S : ℕ) (M : GKMod R S) (N : Submodule ℂ M.V) (hN : KStable M.act N) (k : ℕ) (Z : Mat R S),
    IsKC Z → ∀ Ψ : (Fin k → NC R S) → N,
      phiN M.act N k (tAct k (restrAct M.act N hN) Z Ψ) = M.act Z (phiN M.act N k Ψ) := by
  first | exact @GlobalTheory.SteepMult.Equivariance.phiN_tAct | exact GlobalTheory.SteepMult.Equivariance.phiN_tAct | (intros; apply GlobalTheory.SteepMult.Equivariance.phiN_tAct <;> assumption)
end
section
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult GlobalTheory.TensorHW GlobalTheory.BlockReps
open Matrix
open scoped Kronecker
namespace GlobalTheory.UnitaryTrick
variable {R S : ℕ}
lemma exists_embedding {W U : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {a₁ : Mat R S →ₗ[ℂ] Module.End ℂ W} {a₂ : Mat R S →ₗ[ℂ] Module.End ℂ U} (h₁ : IsKLieAct a₁) (h₂ : IsKLieAct a₂)
    {Λ : Ix R S → ℚ} {v : W} {u : U} (hv : IsHW a₁ Λ v) (hu : IsHW a₂ Λ u) (hg : gen a₁ v = ⊤) :
    ∃ φ : W →ₗ[ℂ] U, Function.Injective φ ∧ ∀ Z, IsKC Z → ∀ x, φ (a₁ Z x) = a₂ Z (φ x) := by
  let a : Mat R S →ₗ[ℂ] Module.End ℂ (W × U) :=
    { toFun := fun Z => (a₁ Z).prodMap (a₂ Z)
      map_add' := fun Z Z' => by ext <;> simp
      map_smul' := fun c Z => by ext <;> simp }
  have ha : ∀ Z x, a Z x = (a₁ Z x.1, a₂ Z x.2) := fun _ _ => rfl
  have hL : IsKLieAct a := by
    intro Y Z hY hZ
    refine LinearMap.ext fun x => ?_
    simp only [ha, h₁ Y Z hY hZ, h₂ Y Z hY hZ, LinearMap.sub_apply, Module.End.mul_apply, Prod.mk_sub_mk]
  have hw : IsHW a Λ (v, u) := by
    refine ⟨fun h => hv.1 (congrArg Prod.fst h), mem_hw.2 ⟨fun c => ?_, fun c d hcd => ?_⟩⟩
    · rw [ha, (mem_hw.1 hv.2).1, (mem_hw.1 hu.2).1]; rfl
    · rw [ha, (mem_hw.1 hv.2).2 c d hcd, (mem_hw.1 hu.2).2 c d hcd]; rfl
  have hst : KStable a (⨆ μ, wtSub a μ) := by
    intro Z hZ
    refine (iSup_le fun μ x hx => ?_ : (⨆ μ, wtSub a μ) ≤ (⨆ μ, wtSub a μ).comap (a Z))
    exact kc_ind a _ x (fun c d hcd => Submodule.mem_iSup_of_mem _ (shift hL hcd hx)) hZ
  set G := gen a (v, u) with hG
  have hGs : KStable a G := stable_gen _
  have hirr := gen_irred hL hGs (fun x hx => gen_le (Submodule.mem_iSup_of_mem Λ hw.2.1) hst hx) (mem_gen _) hw
  have k1 : ∀ x ∈ G, x.1 = 0 → x = 0 := by
    intro x hx h0
    rcases hirr (G ⊓ LinearMap.ker (LinearMap.fst ℂ W U)) (stable_inf hGs fun Z _ y hy => by
      simp only [LinearMap.mem_ker, LinearMap.fst_apply, ha] at hy ⊢
      rw [hy, map_zero]) inf_le_left with h | h
    · exact (Submodule.eq_bot_iff _).1 h x ⟨hx, h0⟩
    · exact absurd h.2 hv.1
  have k2 : ∀ x ∈ G, x.2 = 0 → x = 0 := by
    intro x hx h0
    rcases hirr (G ⊓ LinearMap.ker (LinearMap.snd ℂ W U)) (stable_inf hGs fun Z _ y hy => by
      simp only [LinearMap.mem_ker, LinearMap.snd_apply, ha] at hy ⊢
      rw [hy, map_zero]) inf_le_left with h | h
    · exact (Submodule.eq_bot_iff _).1 h x ⟨hx, h0⟩
    · exact absurd h.2 hu.1
  have k3 : gen a₁ v ≤ G.map (LinearMap.fst ℂ W U) := by
    refine gen_le ⟨(v, u), mem_gen _, rfl⟩ ?_
    rintro Z hZ _ ⟨y, hy, rfl⟩
    exact ⟨a Z y, hGs Z hZ y hy, rfl⟩
  have hb : Function.Bijective ((LinearMap.fst ℂ W U).domRestrict G) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext (k1 x x.2 hx), fun w => ?_⟩
    obtain ⟨y, hy, rfl⟩ := k3 (hg ▸ Submodule.mem_top : w ∈ gen a₁ v)
    exact ⟨⟨y, hy⟩, rfl⟩
  let e := LinearEquiv.ofBijective _ hb
  have he : ∀ y : G, e.symm y.1.1 = y := fun y => e.symm_apply_apply y
  refine ⟨(LinearMap.snd ℂ W U).domRestrict G ∘ₗ e.symm.toLinearMap, (injective_iff_map_eq_zero _).2 fun x hx => ?_,
    fun Z hZ x => ?_⟩
  · exact e.symm.map_eq_zero_iff.1 (Subtype.ext (k2 _ (e.symm x).2 hx))
  · obtain ⟨y, rfl⟩ := hb.2 x
    change (e.symm (a₁ Z y.1.1)).1.2 = a₂ Z (e.symm y.1.1).1.2
    rw [he y]
    exact congrArg (fun t : G => t.1.2) (he ⟨a Z y, hGs Z hZ _ y.2⟩)
end GlobalTheory.UnitaryTrick
end
end
section
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult GlobalTheory.TensorHW GlobalTheory.BlockReps
open Matrix
open scoped Kronecker
namespace GlobalTheory.UnitaryTrick
variable {R S : ℕ}
lemma HasModel.add {Λ M : Ix R S → ℚ} (h : HasModel Λ) (h' : HasModel M) : HasModel (Λ + M) := by
  obtain ⟨X, _, _, ρ, u, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨Y, _, _, σ, w, k1, k2, k3, k4, k5⟩ := h'
  let τ : Mat R S →ₗ[ℂ] Matrix (X × Y) (X × Y) ℂ :=
    { toFun := fun Z => ρ Z ⊗ₖ 1 + 1 ⊗ₖ σ Z
      map_add' := fun Z Z' => by simp only [map_add, add_kronecker, kronecker_add]; abel
      map_smul' := fun c Z => by simp only [map_smul, smul_kronecker, kronecker_smul, RingHom.id_apply, smul_add] }
  have hτ : ∀ Z, τ Z = ρ Z ⊗ₖ 1 + 1 ⊗ₖ σ Z := fun _ => rfl
  refine ⟨X × Y, inferInstance, inferInstance, τ, fun x => u x.1 * w x.2, fun A B hA hB => ?_, fun a b => ?_,
    fun h0 => ?_, fun a => ?_, fun a b hab => ?_⟩
  · rw [hτ, hτ, hτ, h1 A B hA hB, k1 A B hA hB]
    have e1 : ∀ P Q : Matrix X X ℂ, (P - Q) ⊗ₖ (1 : Matrix Y Y ℂ) = P ⊗ₖ 1 - Q ⊗ₖ 1 := fun P Q => by
      ext i j; simp [sub_mul]
    have e2 : ∀ P Q : Matrix Y Y ℂ, (1 : Matrix X X ℂ) ⊗ₖ (P - Q) = 1 ⊗ₖ P - 1 ⊗ₖ Q := fun P Q => by
      ext i j; simp [mul_sub]
    simp only [add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, e1, e2]
    abel
  · rw [hτ, hτ, conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker, h2, k2, conjTranspose_one,
      conjTranspose_one]
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 h3
    obtain ⟨y, hy⟩ := Function.ne_iff.1 k3
    exact mul_ne_zero hx hy (congrFun h0 (x, y))
  · rw [hτ, add_mulVec, kron_mulVec, kron_mulVec, h4, k4, one_mulVec, one_mulVec]
    ext x
    simp
    ring
  · rw [hτ, add_mulVec, kron_mulVec, kron_mulVec, h5 a b hab, k5 a b hab]
    ext x
    simp
end GlobalTheory.UnitaryTrick
end
end
section
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult GlobalTheory.TensorHW GlobalTheory.BlockReps
open Matrix
open scoped Kronecker
namespace GlobalTheory.UnitaryTrick
variable {R S : ℕ}
lemma hasModel_initial (P : Ix R S → Prop) [DecidablePred P] (hP : ∀ a b, posC a b → P b → P a) :
    HasModel fun x => if P x then 1 else 0 := by
  have hι : Function.Injective (Subtype.val : {x // P x} → Ix R S) := Subtype.val_injective
  refine ⟨{x // P x} → Ix R S, inferInstance, inferInstance, ∑ i, intersection_update_fsHerm_neg_one i, wedge Subtype.val,
    fun A B _ _ => position_lie A B, fun a b => ?_, wedge_ne_zero _ hι, fun a => ?_, fun a b hab => ?_⟩
  · simp [conjTranspose_sum, position_conjTranspose, Eab]
  · rw [position_wedge _ hι]
    · congr 1
      by_cases ha : P a
      · rw [Finset.sum_eq_single ⟨a, ha⟩]
        · simp [Eab, ha]
        · intro l _ hl
          have : a ≠ l := fun h => hl (Subtype.ext h.symm)
          simp [Eab, single_apply, this]
        · simp
      · simp only [ha, if_false, Rat.cast_zero]
        refine Finset.sum_eq_zero fun l _ => ?_
        have : a ≠ l := fun h => ha (h ▸ l.2)
        simp [Eab, single_apply, this]
    · intro x l hx
      rw [Eab, single_apply, if_neg]
      rintro ⟨rfl, rfl⟩
      exact hx ⟨l, rfl⟩
  · rw [position_wedge _ hι]
    · rw [Finset.sum_eq_zero, zero_smul]
      intro l _
      rw [Eab, single_apply, if_neg]
      rintro ⟨rfl, h⟩
      exact posC_ne hab h.symm
    · intro x l hx
      rw [Eab, single_apply, if_neg]
      rintro ⟨rfl, rfl⟩
      exact hx ⟨⟨a, hP _ _ hab l.2⟩, rfl⟩
end GlobalTheory.UnitaryTrick
end
end
section
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult GlobalTheory.TensorHW GlobalTheory.BlockReps
open Matrix
open scoped Kronecker
namespace GlobalTheory.UnitaryTrick
variable {R S : ℕ}
lemma hasModel_nat (N : ℕ) : ∀ n : Ix R S → ℕ, (∀ x, n x ≤ N) → (∀ a b, posC a b → n b ≤ n a) →
    HasModel fun x => (n x : ℚ) := by
  induction N with
  | zero =>
    intro n hn _
    exact hasModel_char _ fun a b _ => by rw [Nat.le_zero.1 (hn a), Nat.le_zero.1 (hn b)]
  | succ N ih =>
    intro n hn hd
    have := (hasModel_initial (fun x => 0 < n x) fun a b hab hb => hb.trans_le (hd a b hab)).add
      (ih (fun x => n x - 1) (fun x => by have := hn x; omega) fun a b hab => by have := hd a b hab; omega)
    convert this using 1
    ext x
    rcases h : n x with _ | m <;> simp [h, add_comm]
end GlobalTheory.UnitaryTrick
end
end
section
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult GlobalTheory.TensorHW GlobalTheory.BlockReps
open Matrix
open scoped Kronecker
namespace GlobalTheory.UnitaryTrick
variable {R S : ℕ}
lemma hasModel_dominant (Λ : Ix R S → ℚ) (h : ∀ a b, posC a b → ∃ k : ℕ, Λ a - Λ b = k) : HasModel Λ := by
  have : ∀ a, ∃ k : ℕ, Λ a - Λ (lastIx a) = k := fun a => by
    rcases lastIx_pos a with e | e
    · exact ⟨0, by rw [← e]; simp⟩
    · exact h _ _ e
  choose n hn using this
  have := (hasModel_char (fun a => Λ (lastIx a)) fun a b hab => by rw [lastIx_eq hab]).add
    (hasModel_nat (Finset.univ.sup n) n (fun x => Finset.le_sup (Finset.mem_univ x)) fun a b hab => by
      obtain ⟨k, hk⟩ := h a b hab
      have h1 := hn a
      have h2 := hn b
      rw [lastIx_eq (same_of_pos hab)] at h1
      have : (n a : ℚ) = n b + k := by linarith
      have : n a = n b + k := by exact_mod_cast this
      omega)
  convert this using 1
  ext x
  simp [← hn x]
end GlobalTheory.UnitaryTrick
end
end
section
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult GlobalTheory.TensorHW GlobalTheory.BlockReps
open Matrix
open scoped Kronecker
namespace GlobalTheory.UnitaryTrick
variable {R S : ℕ}
theorem exists_isUnitary : ∀ (R S : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (actW : Mat R S →ₗ[ℂ] Module.End ℂ W) (Λ : Ix R S → ℚ) (v : W), IsKLieAct actW →
    (∀ w, w ∈ ⨆ μ : Ix R S → ℚ, wtSub actW μ) → IsHW actW Λ v → GlobalTheory.BlockReps.gen actW v = ⊤ →
    ∃ B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ, IsUnitary actW B := by
  intro R S W _ _ _ actW Λ v hL _ hv hg
  obtain ⟨X, _, _, ρ, u, h1, h2, h3, h4, h5⟩ := hasModel_dominant Λ fun a b hab =>
    hw_dominant hL (W := ⊤) (fun _ _ _ _ => Submodule.mem_top) Submodule.mem_top hv hab
  let a₂ : Mat R S →ₗ[ℂ] Module.End ℂ (X → ℂ) := toLin'.toLinearMap ∘ₗ ρ
  have ha : ∀ Z x, a₂ Z x = ρ Z *ᵥ x := fun _ _ => rfl
  have hL₂ : IsKLieAct a₂ := by
    intro Y Z hY hZ
    refine LinearMap.ext fun x => ?_
    simp only [ha, h1 Y Z hY hZ, LinearMap.sub_apply, Module.End.mul_apply, sub_mulVec, mulVec_mulVec]
  obtain ⟨φ, hφ, hφa⟩ := exists_embedding hL hL₂ hv ⟨h3, mem_hw.2 ⟨h4, h5⟩⟩ hg
  refine ⟨LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun x y => star (φ x) ⬝ᵥ φ y)
    (fun _ _ _ => by simp [add_dotProduct]) (fun _ _ _ => by simp [smul_dotProduct])
    (fun _ _ _ => by simp [dotProduct_add]) (fun _ _ _ => by simp [dotProduct_smul]),
    fun x y => ?_, fun x hx => ?_, fun a b hab x y => ?_⟩
  · simp only [LinearMap.mk₂'ₛₗ_apply]
    rw [← star_dotProduct]
  · simp only [LinearMap.mk₂'ₛₗ_apply]
    open ComplexOrder in
    exact (Complex.pos_iff.1 (dotProduct_star_self_pos_iff.2 fun h => hx (hφ (h.trans φ.map_zero.symm)))).1
  · have hba : sameBlock b a := by cases a <;> cases b <;> simp_all [sameBlock]
    simp only [LinearMap.mk₂'ₛₗ_apply]
    rw [hφa _ (isKC_Eab hab), hφa _ (isKC_Eab hba), ha, ha, star_mulVec, h2, dotProduct_mulVec]
end GlobalTheory.UnitaryTrick
end
end
section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.highest_weight_module_unitary_form : ∀ (R S : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (actW : Mat R S →ₗ[ℂ] Module.End ℂ W) (Λ : Ix R S → ℚ) (v : W), IsKLieAct actW →
    (∀ w, w ∈ ⨆ μ : Ix R S → ℚ, wtSub actW μ) → IsHW actW Λ v → GlobalTheory.BlockReps.gen actW v = ⊤ →
    ∃ B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ, IsUnitary actW B := by
  first | exact @GlobalTheory.UnitaryTrick.exists_isUnitary | exact GlobalTheory.UnitaryTrick.exists_isUnitary | (intros; apply GlobalTheory.UnitaryTrick.exists_isUnitary <;> assumption)
end
section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
namespace GlobalTheory.SteepMult
theorem hw_tensor_one : ∀ (R S : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (actW : Mat R S →ₗ[ℂ] Module.End ℂ W) (Λ : Ix R S → ℚ) (v : W), IsKLieAct actW →
    (∀ w, w ∈ ⨆ μ : Ix R S → ℚ, wtSub actW μ) → IsHW actW Λ v → GlobalTheory.BlockReps.gen actW v = ⊤ →
    ∀ (ν : Ix R S → ℚ) (y : (Fin 1 → NC R S) → W), IsHW (tAct 1 actW) ν y →
      ∃ a b, ¬ sameBlock a b ∧ ν = GlobalTheory.RealLift.addRoot Λ a b := by
  intro R S W _ _ _ actW Λ v hL hwts hv hgen ν y hy
  have hirr : ∀ U, KStable actW U → U = ⊥ ∨ U = ⊤ := by
    intro U hU
    rcases GlobalTheory.BlockReps.gen_irred (W := ⊤) hL (fun Z _ w _ => Submodule.mem_top) (fun w _ => hwts w)
      Submodule.mem_top hv U hU (hgen ▸ le_top) with h | h
    · exact Or.inl h
    · exact Or.inr (top_le_iff.1 (hgen ▸ GlobalTheory.BlockReps.gen_le h hU))
  obtain ⟨φ, hφ, h1, h2⟩ := GlobalTheory.TensorHW.exists_dual hL hv hirr
  obtain ⟨hy0, hy⟩ := hy
  rw [GlobalTheory.TensorHW.mem_hw] at hy
  obtain ⟨hyw, hyr⟩ := hy
  have hupd : ∀ (g : Fin 1 → NC R S) (x : NC R S), Function.update g 0 x = fun _ => x := by
    intro g x; funext i; rw [Subsingleton.elim i 0]; simp
  have hex : ∃ x : NC R S, φ (y fun _ => x) ≠ 0 := by
    by_contra hne
    push_neg at hne
    have hall : ∀ g, φ (y g) = 0 := fun g => by
      have : g = fun _ => g 0 := by funext i; rw [Subsingleton.elim i 0]
      rw [this]; exact hne _
    have hbot := GlobalTheory.TensorHW.ker_bot hL hirr φ hφ h1 h2 (Submodule.span ℂ (Set.range y)) ?_ ?_
    · apply hy0
      funext g
      have : y g ∈ Submodule.span ℂ (Set.range y) := Submodule.subset_span ⟨g, rfl⟩
      rw [hbot] at this
      exact this
    · rw [Submodule.span_le]; rintro _ ⟨g, rfl⟩; exact hall g
    · intro a b hab
      rw [Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      have := congrFun (hyr a b hab) g
      rw [tAct_apply] at this
      simp only [Pi.zero_apply] at this
      show actW (Eab a b) (y g) ∈ Submodule.span ℂ (Set.range y)
      rw [eq_neg_of_add_eq_zero_left this]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun x _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  obtain ⟨x, hx⟩ := hex
  refine ⟨x.1.1, x.1.2, x.2, funext fun c => ?_⟩
  have := congrArg φ (congrFun (hyw c) (fun _ => x))
  rw [tAct_apply] at this
  simp only [Fin.sum_univ_one, adP_Eab_diag, hupd, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, map_add, map_smul, h1, Pi.smul_apply, smul_eq_mul] at this
  have key : ((ν c : ℚ) : ℂ) = ((GlobalTheory.RealLift.addRoot Λ x.1.1 x.1.2 c : ℚ) : ℂ) := by
    apply mul_right_cancel₀ hx
    rw [← this]
    simp only [GlobalTheory.RealLift.addRoot]
    split_ifs <;> push_cast <;> ring
  exact_mod_cast key
end GlobalTheory.SteepMult
end
section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.highest_weight_tensor_root_shift : ∀ (R S : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (actW : Mat R S →ₗ[ℂ] Module.End ℂ W) (Λ : Ix R S → ℚ) (v : W), IsKLieAct actW →
    (∀ w, w ∈ ⨆ μ : Ix R S → ℚ, wtSub actW μ) → IsHW actW Λ v → GlobalTheory.BlockReps.gen actW v = ⊤ →
    ∀ (ν : Ix R S → ℚ) (y : (Fin 1 → NC R S) → W), IsHW (tAct 1 actW) ν y →
      ∃ a b, ¬ sameBlock a b ∧ ν = GlobalTheory.RealLift.addRoot Λ a b := by
  first | exact @GlobalTheory.SteepMult.hw_tensor_one | exact GlobalTheory.SteepMult.hw_tensor_one | (intros; apply GlobalTheory.SteepMult.hw_tensor_one <;> assumption)
end
section
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
namespace GlobalTheory.SteepMult
theorem section1_mem_orthogonal_ker : ∀ (R S : ℕ) (M : GKMod R S) (N : Submodule ℂ M.V), KStable M.act N →
    ∀ (B : N →ₗ⋆[ℂ] N →ₗ[ℂ] ℂ) (k : ℕ) (Ψ : (Fin (k + 1) → NC R S) → N),
    Ψ ∈ ((filt M.act N k).comap (phiN M.act N (k + 1))).orthogonalBilin (formT (k + 1) B) →
    ∀ i g, section1 Ψ i g ∈ (LinearMap.ker (phiN M.act N 1)).orthogonalBilin (formT 1 B) := by
  intro R S M N hN B k Ψ hΨ i g
  classical
  rw [Submodule.mem_orthogonalBilin_iff]
  intro x hx
  let Φ : (Fin (k + 1) → NC R S) → N := fun g' =>
    if ∀ j, j ≠ i → g' j = g j then x (fun _ => g' i) else 0
  have hΦ : Φ ∈ (filt M.act N k).comap (phiN M.act N (k + 1)) := by
    rw [Submodule.mem_comap]
    apply GlobalTheory.T.filtration_step_from_section_kernel R S M N hN k i Φ
    intro g''
    by_cases h : ∀ j, j ≠ i → g'' j = g j
    · have e : section1 Φ i g'' = x := by
        funext h'
        simp only [section1, Φ]
        rw [if_pos (fun j hj => by rw [Function.update_of_ne hj]; exact h j hj)]
        simp only [Function.update_self]
        congr 1
        funext j
        rw [Subsingleton.elim j 0]
      rw [e]
      exact hx
    · have e : section1 Φ i g'' = 0 := by
        funext h'
        simp only [section1, Φ]
        rw [if_neg]
        · rfl
        · intro hc
          apply h
          intro j hj
          have := hc j hj
          rwa [Function.update_of_ne hj] at this
      rw [e, map_zero]
  have h0 : formT (k + 1) B Φ Ψ = 0 := (Submodule.mem_orthogonalBilin_iff.1 hΨ) Φ hΦ
  have key : formT (k + 1) B Φ Ψ = ∑ y, B (x (fun _ => y)) (Ψ (Function.update g i y)) := by
    rw [formT_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Function.update g i)))]
    · rw [Finset.sum_image (fun a _ b _ hab => Function.update_injective g i hab)]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Φ]
      rw [if_pos (fun j hj => Function.update_of_ne hj _ _)]
      simp only [Function.update_self]
    · intro g' _ hg'
      simp only [Φ]
      rw [if_neg, map_zero, LinearMap.zero_apply]
      intro hc
      apply hg'
      rw [Finset.mem_image]
      refine ⟨g' i, Finset.mem_univ _, ?_⟩
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj, hc j hj]
  show formT 1 B x (section1 Ψ i g) = 0
  rw [key] at h0
  rw [formT_apply]
  refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (NC R S)) _ _ fun h => ?_).trans h0
  simp only [section1, Equiv.funUnique_apply]
  congr 2
  congr 1
  funext j
  rw [Subsingleton.elim j default]
end GlobalTheory.SteepMult
end
end
section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.section_orthogonal_kernel : ∀ (R S : ℕ) (M : GKMod R S) (N : Submodule ℂ M.V), KStable M.act N →
    ∀ (B : N →ₗ⋆[ℂ] N →ₗ[ℂ] ℂ) (k : ℕ) (Ψ : (Fin (k + 1) → NC R S) → N),
    Ψ ∈ ((filt M.act N k).comap (phiN M.act N (k + 1))).orthogonalBilin (formT (k + 1) B) →
    ∀ i g, section1 Ψ i g ∈ (LinearMap.ker (phiN M.act N 1)).orthogonalBilin (formT 1 B) := by
  first | exact @GlobalTheory.SteepMult.section1_mem_orthogonal_ker | exact GlobalTheory.SteepMult.section1_mem_orthogonal_ker | (intros; apply GlobalTheory.SteepMult.section1_mem_orthogonal_ker <;> assumption)
end
section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
namespace GlobalTheory.SteepMult
theorem orthogonal_kstable_compl : ∀ (R S : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (actW : Mat R S →ₗ[ℂ] Module.End ℂ W) (B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ), IsUnitary actW B →
    ∀ U : Submodule ℂ W, KStable actW U → KStable actW (U.orthogonalBilin B) ∧ U ⊔ U.orthogonalBilin B = ⊤ := by
  intro R S W _ _ _ actW B hB U hU
  obtain ⟨_, hpos, hadj⟩ := hB
  constructor
  · intro X hX x hx
    refine GlobalTheory.TensorHW.kc_ind actW (U.orthogonalBilin B) x (fun a b hab => ?_) hX
    rw [Submodule.mem_orthogonalBilin_iff] at hx ⊢
    intro n hn
    have hba : sameBlock b a := by
      cases a <;> cases b <;> simp_all [sameBlock]
    have h := hadj b a hba n x
    show B n (actW (Eab a b) x) = 0
    rw [← h]
    exact hx _ (hU _ (GlobalTheory.TensorHW.isKC_Eab hba) n hn)
  · have hinf : U ⊓ U.orthogonalBilin B = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨hxU, hxo⟩ := Submodule.mem_inf.mp hx
      rw [Submodule.mem_orthogonalBilin_iff] at hxo
      have h0 : B x x = 0 := hxo x hxU
      rw [Submodule.mem_bot]
      by_contra hne
      have h := hpos x hne
      rw [h0] at h
      simp at h
    let b := Module.finBasis ℂ U
    let ψ : W →ₗ[ℂ] (Fin (Module.finrank ℂ U) → ℂ) := LinearMap.pi (fun i => B (b i : W))
    have hker : LinearMap.ker ψ ≤ U.orthogonalBilin B := by
      intro x hx
      rw [LinearMap.mem_ker] at hx
      rw [Submodule.mem_orthogonalBilin_iff]
      intro n hn
      have hf : (B.flip x).comp U.subtype = 0 := by
        refine b.ext (fun i => ?_)
        have h := congrFun hx i
        simpa [ψ] using h
      have h := LinearMap.congr_fun hf ⟨n, hn⟩
      simpa using h
    have h1 := LinearMap.finrank_range_add_finrank_ker ψ
    have h2 : Module.finrank ℂ (LinearMap.range ψ) ≤ Module.finrank ℂ U := by
      have h := Submodule.finrank_le (LinearMap.range ψ)
      simpa using h
    have h3 := Submodule.finrank_mono hker
    have h4 := Submodule.finrank_sup_add_finrank_inf_eq U (U.orthogonalBilin B)
    rw [hinf, finrank_bot] at h4
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    omega
end GlobalTheory.SteepMult
end
section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.unitary_form_orthogonal_complement : ∀ (R S : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (actW : Mat R S →ₗ[ℂ] Module.End ℂ W) (B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ), IsUnitary actW B →
    ∀ U : Submodule ℂ W, KStable actW U → KStable actW (U.orthogonalBilin B) ∧ U ⊔ U.orthogonalBilin B = ⊤ := by
  first | exact @GlobalTheory.SteepMult.orthogonal_kstable_compl | exact GlobalTheory.SteepMult.orthogonal_kstable_compl | (intros; apply GlobalTheory.SteepMult.orthogonal_kstable_compl <;> assumption)
end
section
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
namespace GlobalTheory.SteepMult
theorem multOne : GlobalTheory.RealLift.MultOne := by
  intro R S M Λ v hv hgen hsteep w hw
  classical
  have hML : IsKLieAct M.act := fun Y Z _ _ => M.lie Y Z
  obtain ⟨hfin, hlie, hwts, hvN, hgenN⟩ := GlobalTheory.T.generated_submodule_highest_weight_structure R S M Λ v hv
  have hN : KStable M.act (GlobalTheory.BlockReps.gen M.act v) := GlobalTheory.BlockReps.stable_gen (act := M.act) v
  set N := GlobalTheory.BlockReps.gen M.act v with hNdef
  haveI : FiniteDimensional ℂ N := hfin
  set A := restrAct M.act N hN with hA
  set v₀ : N := ⟨v, GlobalTheory.BlockReps.mem_gen v⟩ with hv₀
  obtain ⟨B, hB⟩ := GlobalTheory.T.highest_weight_module_unitary_form R S N A Λ v₀ hlie hwts hvN hgenN
  set c : ℚ := GlobalTheory.BlockReps.casVal Λ with hc

  have hcasN : ∀ x : N, GlobalTheory.BlockReps.casK A x = ((c : ℚ) : ℂ) • x := by
    have hker := GlobalTheory.BlockReps.stable_ker (act := A) hlie ((c : ℚ) : ℂ) 1
    have hv1 : v₀ ∈ LinearMap.ker ((GlobalTheory.BlockReps.casK A - ((c : ℚ) : ℂ) • 1) ^ 1) := by
      rw [pow_one, LinearMap.mem_ker, LinearMap.sub_apply, GlobalTheory.BlockReps.casK_hw hlie hvN.2]
      simp [hc]
    have htop := GlobalTheory.BlockReps.gen_le hv1 hker
    rw [hgenN] at htop
    intro x
    have := htop (Submodule.mem_top (x := x))
    rw [pow_one, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
    simpa using this
  set P1 := (LinearMap.ker (phiN M.act N 1)).orthogonalBilin (formT 1 B) with hP1
  have hU1 := GlobalTheory.T.isUnitary_tAct_formT_of_isUnitary R S 1 N A B hB

  have hpos : ∀ x ∈ P1, x ≠ 0 → ((((R + S : ℕ) : ℚ) + c : ℚ) : ℝ) * (formT 1 B x x).re <
      (formT 1 B x (GlobalTheory.BlockReps.casK (tAct 1 A) x)).re := by
    have hL1 := GlobalTheory.T.tensor_action_is_lie_action R S 1 N A hlie
    have hW1 := GlobalTheory.T.tensor_action_weight_decomposition R S 1 N A hwts
    have hkerS : KStable (tAct 1 A) (LinearMap.ker (phiN M.act N 1)) := fun Z hZ x hx => by
      rw [LinearMap.mem_ker] at hx ⊢
      rw [GlobalTheory.T.filtration_map_equivariant R S M N hN 1 Z hZ, hx, map_zero]
    have hPS := (GlobalTheory.T.unitary_form_orthogonal_complement R S _ (tAct 1 A) (formT 1 B) hU1 _ hkerS).1
    refine GlobalTheory.T.casimir_lower_bound_on_stable_subspace R S _ (tAct 1 A) (formT 1 B) _ hL1 hW1 hU1 P1 hPS ?_
    intro ν y hyP hy
    obtain ⟨a, b, hab, rfl⟩ := GlobalTheory.T.highest_weight_tensor_root_shift R S N A Λ v₀ hlie hwts hvN hgenN ν y hy
    have hφ0 : phiN M.act N 1 y ≠ 0 := by
      intro h0
      have h1 := (Submodule.mem_orthogonalBilin_iff.1 hyP) y (LinearMap.mem_ker.2 h0)
      have hp := hU1.2.1 y hy.1
      have h1' : formT 1 B y y = 0 := h1
      rw [h1'] at hp
      simp at hp
    have hhw : IsHW M.act (GlobalTheory.RealLift.addRoot Λ a b) (phiN M.act N 1 y) := by
      refine ⟨hφ0, ?_⟩
      have hy2 := GlobalTheory.TensorHW.mem_hw.1 hy.2
      refine GlobalTheory.TensorHW.mem_hw.2 ⟨fun d => ?_, fun d e hde => ?_⟩
      · rw [← GlobalTheory.T.filtration_map_equivariant R S M N hN 1 _ (GlobalTheory.TensorHW.isKC_Eab (GlobalTheory.TensorHW.same_refl d)), hy2.1 d, map_smul]
      · rw [← GlobalTheory.T.filtration_map_equivariant R S M N hN 1 _ (GlobalTheory.TensorHW.isKC_Eab (GlobalTheory.TensorHW.same_of_pos hde)), hy2.2 d e hde, map_zero]
    have := hsteep a b hab _ hhw
    rw [GlobalTheory.T.block_casimir_eq_real_casimir, hc, GlobalTheory.T.block_casimir_eq_real_casimir]
    linarith

  have hno : ∀ (k : ℕ) (Ψ : (Fin (k + 1) → NC R S) → N), Ψ ≠ 0 → Ψ ∈ hwSub (tAct (k + 1) A) Λ →
      (∀ i g, section1 Ψ i g ∈ P1) → False := by
    intro k Ψ hΨ hhw hsec
    set tm : ((Fin 1 → NC R S) → N) → ℝ := fun x => (formT 1 B x (GlobalTheory.BlockReps.casK (tAct 1 A) x)).re -
        ((R + S : ℕ) : ℝ) * (formT 1 B x x).re - (formT 1 B x (fun h => GlobalTheory.BlockReps.casK A (x h))).re with htm
    have hsc : ∀ x : (Fin 1 → NC R S) → N, (formT 1 B x (fun h => GlobalTheory.BlockReps.casK A (x h))).re =
        (c : ℝ) * (formT 1 B x x).re := by
      intro x
      have e : (fun h => GlobalTheory.BlockReps.casK A (x h)) = ((c : ℚ) : ℂ) • x := funext fun h => hcasN _
      rw [e, map_smul, smul_eq_mul]
      have : ((c : ℚ) : ℂ) = ((c : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.re_ofReal_mul]
    have hterm : ∀ x ∈ P1, 0 ≤ tm x ∧ (x ≠ 0 → 0 < tm x) := by
      intro x hx
      have hpos' : x ≠ 0 → 0 < tm x := fun hne => by
        have := hpos x hx hne
        simp only [htm, hsc]
        push_cast at this ⊢
        linarith
      refine ⟨?_, hpos'⟩
      by_cases h0 : x = 0
      · simp [htm, h0]
      · exact (hpos' h0).le
    have hI := GlobalTheory.T.casimir_section_sum_identity R S (k + 1) N A B hB Ψ
    have hcasT : GlobalTheory.BlockReps.casK (tAct (k + 1) A) Ψ = ((c : ℚ) : ℂ) • Ψ :=
      GlobalTheory.BlockReps.casK_hw (GlobalTheory.T.tensor_action_is_lie_action R S (k + 1) N A hlie) hhw
    have hpt : (fun g => GlobalTheory.BlockReps.casK A (Ψ g)) = ((c : ℚ) : ℂ) • Ψ := funext fun g => hcasN _
    rw [hcasT, hpt, sub_self, mul_zero] at hI
    obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 hΨ
    have hne : section1 Ψ 0 g₀ ≠ 0 := by
      intro h
      have := congrFun h (fun _ => g₀ 0)
      simp only [section1, Function.update_eq_self, Pi.zero_apply] at this
      exact hg₀ this
    have hpos2 : 0 < ∑ i, ∑ g, tm (section1 Ψ i g) := by
      refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun g _ => (hterm _ (hsec i g)).1) ⟨0, Finset.mem_univ _, ?_⟩
      exact Finset.sum_pos' (fun g _ => (hterm _ (hsec 0 g)).1) ⟨g₀, Finset.mem_univ _, (hterm _ (hsec 0 g₀)).2 hne⟩
    exact absurd hI (not_le.2 hpos2)

  have hdesc : ∀ k, w ∈ filt M.act N k → w ∈ N := by
    intro k
    induction k with
    | zero => exact fun h => (GlobalTheory.T.filtration_stable_and_increasing R S M N hN 0).2.2 h
    | succ k ih =>
      intro hk
      by_cases hwk : w ∈ filt M.act N k
      · exact ih hwk
      exfalso
      obtain ⟨hFs, hFeq, -⟩ := GlobalTheory.T.filtration_stable_and_increasing R S M N hN k
      rw [hFeq, sup_comm] at hk
      obtain ⟨Ψ, hΨP, hΨ0, hΨhw⟩ := GlobalTheory.T.exists_highestWeight_orthogonal_comap_of_mem_range_sup R S ((Fin (k + 1) → NC R S) → N) (tAct (k + 1) A) (formT (k + 1) B) M.V
        M.act (phiN M.act N (k + 1)) (filt M.act N k) Λ w (GlobalTheory.T.isUnitary_tAct_formT_of_isUnitary R S (k + 1) N A B hB) hFs
        (fun Z hZ x => GlobalTheory.T.filtration_map_equivariant R S M N hN (k + 1) Z hZ x) hk hw hwk
      exact hno k Ψ hΨ0 hΨhw (GlobalTheory.T.section_orthogonal_kernel R S M N hN B k Ψ hΨP)
  obtain ⟨k, hk⟩ := GlobalTheory.T.generated_module_filtration_exhaustive R S M Λ v hv hgen w
  have hwN := hdesc k hk
  by_cases hw0 : w = 0
  · exact ⟨0, by simp [hw0]⟩
  obtain ⟨-, hspan⟩ := GlobalTheory.BlockReps.hw_unique hML hN (GlobalTheory.BlockReps.mem_gen v) hv hwN ⟨hw0, hw⟩
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hspan
  exact ⟨d, hd.symm⟩
end GlobalTheory.SteepMult
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.RealLift.MultOne := by
  first | exact @GlobalTheory.SteepMult.multOne | exact GlobalTheory.SteepMult.multOne | (intros; apply GlobalTheory.SteepMult.multOne <;> assumption)
