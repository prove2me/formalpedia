-- Prove2me | solution 1 for Mata2024.Bridges.geometricSqueeze
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T15:07:48.874352+00:00
-- url     : https://prove2.me/submissions/1b3da49e-8b1a-49ab-8a32-b479cc85ff01

import Mathlib
open Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

private def halfDist {E : Type} (f g : ℝ → E → ℝ) : ℝ≥0∞ :=
  ⨆ (x : ℝ) (i : E), if 0 ≤ x then ENNReal.ofReal |f x i-g x i| else 0

-- PROVE2ME TARGET PREAMBLE END
theorem solution {E : Type} (D : (ℝ → E → ℝ) → Prop)
    (G : (ℝ → E → ℝ) → (ℝ → E → ℝ))
    (v lo hi : ℝ → E → ℝ) (k : ℝ≥0∞) (hk : k < 1)
    (hlo : D lo) (hhi : D hi)
    (hd : (⨆ (x : ℝ) (i : E), if 0 ≤ x then ENNReal.ofReal |lo x i-hi x i| else 0) < ⊤)
    (hlohi : ∀ x ≥ 0, ∀ i, lo x i ≤ v x i ∧ v x i ≤ hi x i)
    (hInv : ∀ f, D f → D (G f))
    (hLower : ∀ f, D f → (∀ x ≥ 0, ∀ i, f x i ≤ v x i) →
      ∀ x ≥ 0, ∀ i, G f x i ≤ v x i)
    (hUpper : ∀ h, D h → (∀ x ≥ 0, ∀ i, v x i ≤ h x i) →
      ∀ x ≥ 0, ∀ i, v x i ≤ G h x i)
    (hCon : ∀ f h, D f → D h →
      (⨆ (x : ℝ) (i : E), if 0 ≤ x then ENNReal.ofReal |f x i-h x i| else 0) < ⊤ →
      (⨆ (x : ℝ) (i : E), if 0 ≤ x then ENNReal.ofReal |G f x i-G h x i| else 0) ≤
        k*(⨆ (x : ℝ) (i : E), if 0 ≤ x then ENNReal.ofReal |f x i-h x i| else 0))
    :
    let l := fun n : ℕ => G^[n] lo
    let h := fun n : ℕ => G^[n] hi
    (∀ n x, 0 ≤ x → ∀ i, l n x i ≤ v x i ∧ v x i ≤ h n x i) ∧
    (∀ n, (⨆ (x : ℝ) (i : E), if 0 ≤ x then ENNReal.ofReal |l n x i-h n x i| else 0)
      ≤ k^n*(⨆ (x : ℝ) (i : E), if 0 ≤ x then ENNReal.ofReal |lo x i-hi x i| else 0)) ∧
    Tendsto (fun n => ⨆ (x : ℝ) (i : E), if 0 ≤ x then ENNReal.ofReal |l n x i-v x i| else 0) atTop (𝓝 0) ∧
    Tendsto (fun n => ⨆ (x : ℝ) (i : E), if 0 ≤ x then ENNReal.ofReal |h n x i-v x i| else 0) atTop (𝓝 0) := by
  dsimp only
  change _ ∧ (∀ n, halfDist (G^[n] lo) (G^[n] hi) ≤ k^n*halfDist lo hi) ∧
    Tendsto (fun n => halfDist (G^[n] lo) v) atTop (𝓝 0) ∧
    Tendsto (fun n => halfDist (G^[n] hi) v) atTop (𝓝 0)
  have hD (f : ℝ → E → ℝ) (hf : D f) (n : ℕ) : D (G^[n] f) := by
    induction n with
    | zero => exact hf
    | succ n ih => rw [Function.iterate_succ_apply']; exact hInv _ ih
  have hbounds (n : ℕ) : ∀ x ≥ 0, ∀ i, G^[n] lo x i ≤ v x i ∧ v x i ≤ G^[n] hi x i := by
    induction n with
    | zero => exact hlohi
    | succ n ih =>
      intro x hx i
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact ⟨hLower _ (hD lo hlo n) (fun y hy j => (ih y hy j).1) x hx i,
        hUpper _ (hD hi hhi n) (fun y hy j => (ih y hy j).2) x hx i⟩
  have hgeom (n : ℕ) : halfDist (G^[n] lo) (G^[n] hi) ≤ k^n*halfDist lo hi := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hfinite : halfDist (G^[n] lo) (G^[n] hi) < ⊤ := ih.trans_lt
        ((ENNReal.mul_ne_top (ENNReal.pow_ne_top hk.ne_top) hd.ne).lt_top)
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      calc
        _ ≤ k*halfDist (G^[n] lo) (G^[n] hi) := hCon _ _ (hD lo hlo n) (hD hi hhi n) hfinite
        _ ≤ k*(k^n*halfDist lo hi) := by gcongr
        _ = _ := by rw [pow_succ',mul_assoc]
  have hGap (n : ℕ) : halfDist (G^[n] lo) v ≤ halfDist (G^[n] lo) (G^[n] hi) ∧
      halfDist (G^[n] hi) v ≤ halfDist (G^[n] lo) (G^[n] hi) := by
    unfold halfDist
    constructor <;> apply iSup_mono <;> intro x <;> apply iSup_mono <;> intro i <;>
      by_cases hx : 0 ≤ x
    all_goals simp only [hx,if_true,if_false]
    all_goals try exact le_rfl
    all_goals
      have ⟨hl,hh⟩ := hbounds n x hx i
      have hlh := hl.trans hh
      apply ENNReal.ofReal_le_ofReal
      first
      | rw [abs_of_nonpos (sub_nonpos.mpr hl),abs_of_nonpos (sub_nonpos.mpr hlh)]; linarith
      | rw [abs_of_nonneg (sub_nonneg.mpr hh),abs_of_nonpos (sub_nonpos.mpr hlh)]; linarith
  have hlim0 : Tendsto (fun n : ℕ => k^n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hk
  have hlim : Tendsto (fun n : ℕ => k^n*halfDist lo hi) atTop (𝓝 0) := by
    simpa [halfDist] using ENNReal.Tendsto.mul_const hlim0 (Or.inr hd.ne)
  refine ⟨hbounds,hgeom,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) (fun n => (hGap n).1.trans (hgeom n))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) (fun n => (hGap n).2.trans (hgeom n))
