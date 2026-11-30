-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocFlagPf.exists_left
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:55:48.116897+00:00
-- url     : https://prove2.me/submissions/683da8eb-ee7b-4790-8277-0dedfc6a9d12

import Definitions.hex_d0.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneAddOfSq
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Mathlib
import Mathlib.Tactic
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Matrix MeasureTheory
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocFlagPf

section
theorem aux_ker_base {K L : Type} [Field K] [Field L] (ι : K →+* L) {k n : ℕ} (A : Matrix (Fin k) (Fin n) K)
    (z : Fin n → L) (hz : A.map ι *ᵥ z = 0) : z ∈ Submodule.span L (vm ι '' {x | A *ᵥ x = 0}) := by
  classical
  letI : Algebra K L := ι.toAlgebra
  let B := Module.Basis.ofVectorSpace K L
  let S : Finset (Module.Basis.ofVectorSpaceIndex K L) := Finset.univ.biUnion (fun i : Fin n => (B.repr (z i)).support)
  let zb : Module.Basis.ofVectorSpaceIndex K L → (Fin n → K) := fun β i => B.repr (z i) β
  have hdec : z = ∑ β ∈ S, (B β) • vm ι (zb β) := by
    funext i
    rw [Finset.sum_apply]
    have h1 : z i = ∑ β ∈ (B.repr (z i)).support, (B.repr (z i) β) • B β := by
      conv_lhs => rw [← B.linearCombination_repr (z i)]
      rfl
    have hsub : (B.repr (z i)).support ⊆ S := fun β hβ => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hβ⟩
    conv_lhs => rw [h1]
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl (fun β _ => ?_)
      rw [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, mul_comm]
      rfl
    · intro β _ hβ
      rw [Finsupp.notMem_support_iff.mp hβ, zero_smul]
  have hker : ∀ β, A *ᵥ zb β = 0 := by
    intro β
    funext r
    have h0 : ∑ i, A r i • z i = 0 := by
      have := congrFun hz r
      rw [Pi.zero_apply] at this
      rw [← this]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      exact Finset.sum_congr rfl (fun i _ => Algebra.smul_def _ _)
    have h1 := congrArg (fun w => B.repr w β) h0
    simp only [map_sum, map_smul, map_zero, Finsupp.coe_zero, Pi.zero_apply, Finsupp.finset_sum_apply,
      Finsupp.smul_apply, smul_eq_mul] at h1
    exact h1
  rw [hdec]
  exact Submodule.sum_mem _ (fun β _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨zb β, hker β, rfl⟩))

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem aux_conj_emb (f : E →+* ℂ) (x : E) : f (conjE E x) = starRingEnd ℂ (f x) :=
  IsCMField.complexEmbedding_complexConj E f x

theorem aux_vm_mem (v : InfinitePlace E) (W : Submodule E (Fin n → E)) {x : Fin n → E} (hx : x ∈ W) :
    (fun i => v.embedding (x i)) ∈ locSub v W := Submodule.subset_span ⟨x, hx, rfl⟩

theorem aux_locSub_perp (v : InfinitePlace E) (W : Submodule E (Fin n → E)) :
    perp (starRingEnd ℂ) (locSub v W) = locSub v (perp (conjE E) W) := by
  apply le_antisymm
  · intro y hy
    set b := Module.finBasis E W with hb
    let A : Matrix (Fin (Module.finrank E W)) (Fin n) E := Matrix.of fun j i => conjE E ((b j : Fin n → E) i)
    have hz : A.map v.embedding *ᵥ y = 0 := by
      funext j
      have h := hy (fun i => v.embedding ((b j : Fin n → E) i)) (aux_vm_mem v W (b j).2)
      rw [Pi.zero_apply, ← h]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, Matrix.of_apply, aux_conj_emb]
    have h := aux_ker_base v.embedding A y hz
    refine Submodule.span_le.mpr ?_ h
    rintro _ ⟨x, hx, rfl⟩
    refine aux_vm_mem v _ ?_
    intro w hw
    have hbx : ∀ j, ∑ i, conjE E ((b j : Fin n → E) i) * x i = 0 := fun j => congrFun hx j
    have hwi : ∀ i, w i = ∑ j, b.repr ⟨w, hw⟩ j * (b j : Fin n → E) i := by
      intro i
      have e : (∑ j, b.repr ⟨w, hw⟩ j • b j : W) = ⟨w, hw⟩ := b.sum_repr _
      have e2 := congrArg (Subtype.val : W → (Fin n → E)) e
      rw [AddSubmonoidClass.coe_finset_sum] at e2
      have e3 := congrFun e2 i
      rw [Finset.sum_apply] at e3
      exact e3.symm
    calc ∑ i, conjE E (w i) * x i
        = ∑ i, ∑ j, conjE E (b.repr ⟨w, hw⟩ j) * (conjE E ((b j : Fin n → E) i) * x i) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hwi i, map_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun j _ => by rw [map_mul, mul_assoc])
      _ = ∑ j, conjE E (b.repr ⟨w, hw⟩ j) * ∑ i, conjE E ((b j : Fin n → E) i) * x i := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun j _ => by rw [Finset.mul_sum])
      _ = 0 := Finset.sum_eq_zero (fun j _ => by rw [hbx j, mul_zero])
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, hu, rfl⟩ := hw
      have := congrArg v.embedding (hx u hu)
      rw [map_sum, map_zero] at this
      refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) this
      rw [map_mul, aux_conj_emb]
    | zero => simp
    | add p q _ _ hp hq =>
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, hp, hq, add_zero]
    | smul c p _ hp =>
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, hp, mul_zero]

theorem aux_locSub_img (v : InfinitePlace E) (d : GL (Fin n) E) (W : Submodule E (Fin n → E)) :
    img (PositivityTheory.Rg.BcB.D4.locGL v d) (locSub v W) = locSub v (img d W) := by
  have key : ∀ x : Fin n → E, Matrix.toLin' (PositivityTheory.Rg.BcB.D4.locGL v d).val (fun i => v.embedding (x i))
      = fun i => v.embedding (Matrix.toLin' d.val x i) := by
    intro x
    funext i
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    exact (RingHom.map_mulVec v.embedding d.val x i).symm
  unfold img locSub
  rw [Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨Matrix.toLin' d.val x, Submodule.mem_map_of_mem hx, (key x).symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    exact ⟨_, ⟨x, hx, rfl⟩, key x⟩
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
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocFlagPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n k : ℕ}
theorem _root_.solution (v : InfinitePlace E) (W : Submodule E (Fin n → E)) :
    ∃ L : Matrix (Fin (Module.finrank E W)) (Fin n) ℂ, L * (basisMat W).map v.embedding = 1  := by
  set M := (basisMat W).map v.embedding with hM
  have hinj : Function.Injective (Matrix.mulVecLin M) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    have h := aux_ker_base v.embedding (basisMat W) z hz
    refine (Submodule.mem_bot ℂ).mp (Submodule.span_le.mpr ?_ h)
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : x = 0 := by
      have hc : ∑ j, x j • (Module.finBasis E W j) = 0 := by
        apply Subtype.ext
        rw [ZeroMemClass.coe_zero, ← hx]
        funext i
        simp [basisMat, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      have := Fintype.linearIndependent_iff.mp (Module.finBasis E W).linearIndependent x hc
      funext j; exact this j
    rw [hx0]
    show (vm v.embedding (0 : Fin _ → E)) ∈ (⊥ : Submodule ℂ _)
    rw [Submodule.mem_bot]
    funext i; simp [vm]
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.mulVecLin M) (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
  exact hg

