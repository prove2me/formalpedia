-- Prove2me | solution 1 for CVStabilizer.normalizer_eq_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @Anders Rodem
-- created : 2026-11-29T14:33:05.080353+00:00
-- url     : https://prove2.me/submissions/e3c9de56-3f0f-439d-b669-4500983115b8

import Definitions.hex_d7.hex_7e.Def_CVStabilizer_Weyl
open CVStabilizer

private theorem swapForm {n : ℕ} (a b : PhaseSpace n) : omega n a b = -omega n b a := by
  simp only [omega_apply, ← Finset.sum_neg_distrib, neg_sub]

private theorem productLaw {n : ℕ} (v w : PhaseSpace n) :
    weyl v ∘ weyl w =
      (fun ψ => Complex.exp (((Real.pi * omega n v w / 2 : ℝ) : ℂ) * Complex.I) • ψ)
        ∘ weyl (v + w) := by
  funext ψ t
  simp only [weyl, Function.comp_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add,
    add_assoc, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [← add_mul, ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
  congr 2
  simp only [omega_apply, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  simp_rw [mul_comm (w.2 _) (v.1 _)]
  ring
private theorem weylZero (n : ℕ) : weyl (0 : PhaseSpace n) = id := by
  funext ψ t
  simp [weyl]

private theorem omegaSelf {n : ℕ} (w : PhaseSpace n) : omega n w w = 0 := by simp [omega_apply]

private theorem inverseLaw {n : ℕ} (w : PhaseSpace n) : weyl w ∘ weyl (-w) = id := by
  rw [productLaw, map_neg, omegaSelf, neg_zero, add_neg_cancel, weylZero]
  simp
  rfl

private theorem phaseKernel {n : ℕ} (v : PhaseSpace n) (c : ℂ)
    (hc : ∀ (ψ : (Fin n → ℝ) → ℂ) t, c * weyl v ψ t = ψ t) : v = 0 ∧ c = 1 := by
  classical
  have hp : v.1 = 0 := by
    by_contra h
    have htest := hc (fun t => if t = 0 then 1 else 0) 0
    simp [weyl, h] at htest
  have phase : c = 1 := by simpa [weyl, hp] using hc (fun _ => 1) 0
  refine ⟨Prod.ext hp ?_, phase⟩
  funext j
  change v.2 j = 0
  by_contra hj
  have ht := hc (fun _ => 1) (Pi.single j (v.2 j)⁻¹)
  simp [phase, weyl, hp, Pi.single_apply, mul_ite, hj, Complex.exp_pi_mul_I] at ht
  norm_num at ht

private theorem phaseFaithful {n : ℕ} (a b : PhaseSpace n) (c : ℂ)
    (h : ∀ ψ t, c * weyl a ψ t = weyl b ψ t) : a = b ∧ c = 1 := by
  let d := Complex.exp (((Real.pi * omega n a (-b) / 2 : ℝ) : ℂ) * Complex.I)
  have hc := phaseKernel (a + -b) (c * d) (fun ψ t => by
    have e := congrFun (congrFun (productLaw a (-b)) ψ) t
    change weyl a (weyl (-b) ψ) t = d * weyl (a + -b) ψ t at e
    rw [mul_assoc, ← e, h]
    exact congrFun (congrFun (inverseLaw b) ψ) t)
  have hab : a = b := sub_eq_zero.mp hc.1
  refine ⟨hab, ?_⟩
  subst b
  simpa [d, map_neg, omegaSelf] using hc.2

private theorem exchange {n : ℕ} (v w : PhaseSpace n) (ψ : (Fin n → ℝ) → ℂ) (t : Fin n → ℝ) :
    weyl v (weyl w ψ) t = Complex.exp (((Real.pi * omega n v w : ℝ) : ℂ) * Complex.I) * weyl w (weyl v ψ) t := by
  have h₁ := congrFun (congrFun (productLaw v w) ψ) t
  have h₂ := congrFun (congrFun (productLaw w v) ψ) t
  rw [swapForm w v, add_comm w v] at h₂
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₂
  rw [h₁, h₂, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem conjugate {n : ℕ} (v w : PhaseSpace n) (ψ : (Fin n → ℝ) → ℂ) (t : Fin n → ℝ) :
    (weyl v ∘ weyl w ∘ weyl (-v)) ψ t = Complex.exp (((Real.pi * omega n v w : ℝ) : ℂ) * Complex.I) * weyl w ψ t := by
  change weyl v (weyl w (weyl (-v) ψ)) t = _
  rw [exchange v w]
  have h := congrFun (inverseLaw v) ψ
  change weyl v (weyl (-v) ψ) = ψ at h
  rw [h]

private theorem orthTest {n : ℕ} (W : Submodule ℝ (PhaseSpace n)) (v : PhaseSpace n)
    (h : ∀ w ∈ W, Complex.exp (((Real.pi * omega n v w : ℝ) : ℂ) * Complex.I) = 1) :
    v ∈ (omega n).orthogonal W := by
  intro w hw
  rw [swapForm w v, neg_eq_zero]
  by_contra hne
  have key := h ((omega n v w)⁻¹ • w) (W.smul_mem _ hw)
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hne, mul_one, Complex.exp_pi_mul_I] at key
  norm_num at key

theorem solution (n k : ℕ) (u : Fin k → PhaseSpace n)
    (_hiso : ∀ i j, omega n (u i) (u j) = 0) :
    let W : Submodule ℝ (PhaseSpace n) := Submodule.span ℝ (Set.range u)
    let Wω : Submodule ℝ (PhaseSpace n) := (omega n).orthogonal W
    (∀ v : PhaseSpace n, (∀ w ∈ W, weyl v ∘ weyl w = weyl w ∘ weyl v) ↔ v ∈ Wω) ∧
    (∀ v : PhaseSpace n,
      (∀ w ∈ W, ∃ w' ∈ W, weyl v ∘ weyl w ∘ weyl (-v) = weyl w') ↔ v ∈ Wω) := by
  intro W Wω
  have zeroPair (v : PhaseSpace n) (hv : v ∈ Wω) (w : PhaseSpace n) (hw : w ∈ W) :
      omega n v w = 0 := by rw [swapForm v w, hv w hw, neg_zero]
  constructor
  · intro v
    constructor
    · intro hc
      apply orthTest W v
      intro w hw
      apply (phaseFaithful w w _ ?_).2
      intro ψ t
      rw [← conjugate v w]
      have e := congrFun (hc w hw) (weyl (-v) ψ)
      have i := congrFun (inverseLaw v) ψ
      change weyl v (weyl (-v) ψ) = ψ at i
      exact congrFun (e.trans (congrArg (weyl w) i)) t
    · intro hv w hw
      funext ψ t
      simpa [zeroPair v hv w hw] using exchange v w ψ t
  · intro v
    constructor
    · intro hc
      apply orthTest W v
      intro w hw
      obtain ⟨w', _, he⟩ := hc w hw
      apply (phaseFaithful w w' _ ?_).2
      intro ψ t
      rw [← conjugate v w, he]
    · intro hv w hw
      refine ⟨w, hw, ?_⟩
      funext ψ t
      simpa [zeroPair v hv w hw] using conjugate v w ψ t
