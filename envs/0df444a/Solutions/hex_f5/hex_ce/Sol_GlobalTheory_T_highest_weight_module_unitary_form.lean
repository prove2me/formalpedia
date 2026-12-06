-- Prove2me | solution 1 for GlobalTheory.T.highest_weight_module_unitary_form
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:17:00.21455+00:00
-- url     : https://prove2.me/submissions/65b28a00-830c-4b4a-96a4-e1ddcbf86b47

import Mathlib
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightModuleUnitaryForm
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_22.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightModuleUnitaryFormStatement
import Theorems.hex_d8.hex_62.Thm_GlobalTheory_BlockReps_gen_irred
import Theorems.hex_20.hex_ff.Thm_GlobalTheory_BlockReps_gen_le
import Theorems.hex_0c.hex_8d.Thm_GlobalTheory_BlockReps_hw_dominant
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_BlockReps_mem_gen
import Theorems.hex_80.hex_7e.Thm_GlobalTheory_BlockReps_posC_ne
import Theorems.hex_92.hex_e4.Thm_GlobalTheory_BlockReps_shift
import Theorems.hex_c0.hex_23.Thm_GlobalTheory_BlockReps_stable_gen
import Theorems.hex_fb.hex_e9.Thm_GlobalTheory_BlockReps_stable_inf
import Theorems.hex_45.hex_6c.Thm_GlobalTheory_TensorHW_isKC_Eab
import Theorems.hex_5e.hex_82.Thm_GlobalTheory_TensorHW_kc_ind
import Theorems.hex_a4.hex_6b.Thm_GlobalTheory_TensorHW_mem_hw
import Theorems.hex_71.hex_9d.Thm_GlobalTheory_TensorHW_same_of_pos
import Theorems.hex_9a.hex_fd.Thm_GlobalTheory_UnitaryTrick_hasModel_char
import Theorems.hex_d7.hex_1d.Thm_GlobalTheory_UnitaryTrick_kron_mulVec
import Theorems.hex_1d.hex_e3.Thm_GlobalTheory_UnitaryTrick_lastIx_eq
import Theorems.hex_0b.hex_00.Thm_GlobalTheory_UnitaryTrick_lastIx_pos
import Theorems.hex_c6.hex_ce.Thm_GlobalTheory_UnitaryTrick_position_conjTranspose
import Theorems.hex_08.hex_83.Thm_GlobalTheory_UnitaryTrick_position_lie
import Theorems.hex_3f.hex_96.Thm_GlobalTheory_UnitaryTrick_position_wedge
import Theorems.hex_7b.hex_72.Thm_GlobalTheory_UnitaryTrick_wedge_ne_zero
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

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

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
set_option maxHeartbeats 1000000
theorem solution : ∀ (R S : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (actW : Mat R S →ₗ[ℂ] Module.End ℂ W) (Λ : Ix R S → ℚ) (v : W), IsKLieAct actW →
    (∀ w, w ∈ ⨆ μ : Ix R S → ℚ, wtSub actW μ) → IsHW actW Λ v → GlobalTheory.BlockReps.gen actW v = ⊤ →
    ∃ B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ, IsUnitary actW B := by
  first | exact @GlobalTheory.UnitaryTrick.exists_isUnitary | exact GlobalTheory.UnitaryTrick.exists_isUnitary | (intros; apply GlobalTheory.UnitaryTrick.exists_isUnitary <;> assumption)
