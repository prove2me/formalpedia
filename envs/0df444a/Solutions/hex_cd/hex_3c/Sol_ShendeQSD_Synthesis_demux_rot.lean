-- Prove2me | solution 1 for ShendeQSD.Synthesis.demux_rot
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:34:59.946755+00:00
-- url     : https://prove2.me/submissions/6da8d122-0b65-452d-be60-5d39d4c34467

import Definitions.hex_a0.hex_3a.Def_ShendeQSD_Synthesis_muxRot
import Definitions.hex_ef.hex_3a.Def_ShendeQSD_Synthesis_cnotFromSelect
import Definitions.hex_d5.hex_1b.Def_ShendeQSD_Synthesis_rz
import Definitions.hex_cc.hex_c4.Def_ShendeQSD_Synthesis_ry

namespace ShendeQSD.Synthesis

theorem rz_add (a b : ℝ) : rz a * rz b = rz (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rz, Matrix.mul_apply, Matrix.diagonal_apply, ← Complex.exp_add] <;>
    (congr 1; ring)

theorem ry_add (a b : ℝ) : ry a * ry b = ry (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ry, Matrix.mul_apply, Fintype.sum_bool] <;>
    (rw [show ((a:ℂ)+b)/2 = a/2 + b/2 by ring, ] <;> simp only [Complex.cos_add, Complex.sin_add] <;> ring)

theorem rz_neg (a : ℝ) (p q : Bool) : rz (-a) p q = rz a (!p) (!q) := by
  cases p <;> cases q <;> simp [rz, Matrix.diagonal_apply] <;> ring_nf

theorem ry_neg (a : ℝ) (p q : Bool) : ry (-a) p q = ry a (!p) (!q) := by
  cases p <;> cases q <;> simp [ry, neg_div, Real.cos_neg, Real.sin_neg]

theorem muxRot_mul {σ : Type*} [Fintype σ] [DecidableEq σ] (R : ℝ → Matrix Bool Bool ℂ)
    (hadd : ∀ a b, R a * R b = R (a + b)) (a b : σ → ℝ) :
    muxRot R a * muxRot R b = muxRot R (fun s => a s + b s) := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [muxRot, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases h : p2 = q2
  · subst h
    simp [← hadd, Matrix.mul_apply]
  · simp [h]
    

theorem conj_cnot {σ : Type*} [Fintype σ] [DecidableEq σ] (R : ℝ → Matrix Bool Bool ℂ)
    (hneg : ∀ a p q, R (-a) p q = R a (!p) (!q)) (φ : Bool × σ → ℝ) :
    cnotFromSelect (σ := σ) * muxRot R φ * cnotFromSelect (σ := σ) =
      muxRot R (fun s => if s.1 then -φ s else φ s) := by
  ext ⟨p1, p1', p2⟩ ⟨q1, q1', q2⟩
  simp only [cnotFromSelect, muxRot, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  cases p1 <;> cases p1' <;> cases q1 <;> cases q1' <;> by_cases h : p2 = q2 <;>
    simp [h, hneg]


theorem key1 {σ : Type*} [Fintype σ] [DecidableEq σ] (R : ℝ → Matrix Bool Bool ℂ)
    (hadd : ∀ a b, R a * R b = R (a + b))
    (hneg : ∀ a p q, R (-a) p q = R a (!p) (!q)) (θ' θ'' : σ → ℝ) :
    cnotFromSelect (σ := σ) * muxRot R (θ'' ∘ Prod.snd) *
        cnotFromSelect (σ := σ) * muxRot R (θ' ∘ Prod.snd) =
      muxRot R (fun s : Bool × σ => (if s.1 then -θ'' s.2 else θ'' s.2) + θ' s.2) := by
  rw [conj_cnot R hneg, muxRot_mul R hadd]
  rfl

theorem key2 {σ : Type*} [Fintype σ] [DecidableEq σ] (R : ℝ → Matrix Bool Bool ℂ)
    (hadd : ∀ a b, R a * R b = R (a + b))
    (hneg : ∀ a p q, R (-a) p q = R a (!p) (!q)) (θ' θ'' : σ → ℝ) :
    muxRot R (θ' ∘ Prod.snd) * cnotFromSelect (σ := σ) *
        muxRot R (θ'' ∘ Prod.snd) * cnotFromSelect (σ := σ) =
      muxRot R (fun s : Bool × σ => θ' s.2 + (if s.1 then -θ'' s.2 else θ'' s.2)) := by
  rw [mul_assoc (muxRot R (θ' ∘ Prod.snd)), mul_assoc,
    conj_cnot R hneg (θ'' ∘ Prod.snd), muxRot_mul R hadd]
  rfl

theorem demux_aux {σ : Type*} [Fintype σ] [DecidableEq σ] (R : ℝ → Matrix Bool Bool ℂ)
    (hadd : ∀ a b, R a * R b = R (a + b))
    (hneg : ∀ a p q, R (-a) p q = R a (!p) (!q)) :
    (∀ θ : Bool × σ → ℝ, ∃ θ' θ'' : σ → ℝ,
      muxRot R θ = cnotFromSelect (σ := σ) * muxRot R (θ'' ∘ Prod.snd) *
        cnotFromSelect (σ := σ) * muxRot R (θ' ∘ Prod.snd)) ∧
    (∀ θ' θ'' : σ → ℝ, ∃ θ : Bool × σ → ℝ,
      cnotFromSelect (σ := σ) * muxRot R (θ'' ∘ Prod.snd) *
        cnotFromSelect (σ := σ) * muxRot R (θ' ∘ Prod.snd) = muxRot R θ) ∧
    (∀ θ : Bool × σ → ℝ, ∃ θ' θ'' : σ → ℝ,
      muxRot R θ = muxRot R (θ' ∘ Prod.snd) * cnotFromSelect (σ := σ) *
        muxRot R (θ'' ∘ Prod.snd) * cnotFromSelect (σ := σ)) ∧
    (∀ θ' θ'' : σ → ℝ, ∃ θ : Bool × σ → ℝ,
      muxRot R (θ' ∘ Prod.snd) * cnotFromSelect (σ := σ) *
        muxRot R (θ'' ∘ Prod.snd) * cnotFromSelect (σ := σ) = muxRot R θ) := by
  refine ⟨fun θ => ?_, fun θ' θ'' => ⟨_, key1 R hadd hneg θ' θ''⟩, fun θ => ?_,
    fun θ' θ'' => ⟨_, key2 R hadd hneg θ' θ''⟩⟩
  · refine ⟨fun r => (θ (false, r) + θ (true, r)) / 2, fun r => (θ (false, r) - θ (true, r)) / 2, ?_⟩
    rw [key1 R hadd hneg]
    congr 1; funext ⟨b, r⟩; cases b <;> simp <;> ring
  · refine ⟨fun r => (θ (false, r) + θ (true, r)) / 2, fun r => (θ (false, r) - θ (true, r)) / 2, ?_⟩
    rw [key2 R hadd hneg]
    congr 1; funext ⟨b, r⟩; cases b <;> simp <;> ring

end ShendeQSD.Synthesis

open ShendeQSD.Synthesis in
theorem solution {σ : Type*} [Fintype σ] [DecidableEq σ] (R : ℝ → Matrix Bool Bool ℂ)
    (hR : R = rz ∨ R = ry) :
    (∀ θ : Bool × σ → ℝ, ∃ θ' θ'' : σ → ℝ,
      muxRot R θ = cnotFromSelect (σ := σ) * muxRot R (θ'' ∘ Prod.snd) *
        cnotFromSelect (σ := σ) * muxRot R (θ' ∘ Prod.snd)) ∧
    (∀ θ' θ'' : σ → ℝ, ∃ θ : Bool × σ → ℝ,
      cnotFromSelect (σ := σ) * muxRot R (θ'' ∘ Prod.snd) *
        cnotFromSelect (σ := σ) * muxRot R (θ' ∘ Prod.snd) = muxRot R θ) ∧
    (∀ θ : Bool × σ → ℝ, ∃ θ' θ'' : σ → ℝ,
      muxRot R θ = muxRot R (θ' ∘ Prod.snd) * cnotFromSelect (σ := σ) *
        muxRot R (θ'' ∘ Prod.snd) * cnotFromSelect (σ := σ)) ∧
    (∀ θ' θ'' : σ → ℝ, ∃ θ : Bool × σ → ℝ,
      muxRot R (θ' ∘ Prod.snd) * cnotFromSelect (σ := σ) *
        muxRot R (θ'' ∘ Prod.snd) * cnotFromSelect (σ := σ) = muxRot R θ) := by
  rcases hR with rfl | rfl
  · exact demux_aux _ rz_add rz_neg
  · exact demux_aux _ ry_add ry_neg

