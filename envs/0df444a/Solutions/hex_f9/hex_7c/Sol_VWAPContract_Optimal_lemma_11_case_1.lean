-- Prove2me | solution 1 for VWAPContract.Optimal.lemma_11_case_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:03:45.086578+00:00
-- url     : https://prove2.me/submissions/62d8cc9b-1b37-4f03-871f-90facdc2d903

import Mathlib
import Definitions.hex_00.hex_24.Def_VWAPContract_Optimal_Model

set_option autoImplicit false
open MeasureTheory VWAPContract.Optimal

theorem solution {T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : Model T Ω) [IsProbabilityMeasure M.P] (hT : 0 < T)
    (heta : Measurable M.eta) (heta_pos : ∀ ω t, 0 < M.eta ω t)
    (heps : Measurable M.eps)
    (heps_int : ∀ t, Integrable (fun ω => M.eps ω t) M.P)
    (hcond : ∀ t, M.P[fun ω => M.eps ω t | etaAlg M] =ᵐ[M.P] fun _ => M.mu)
    (hvol : Measurable (Function.uncurry M.vol))
    (hvpos : ∀ x e, 0 ≤ x → 0 < e → 0 < M.vol x e)
    (X : (Fin T → ℝ) → (Fin T → ℝ)) (hXm : Measurable X)
    (hXnn : ∀ e : Fin T → ℝ, (∀ t, 0 < e t) → ∀ t, 0 ≤ X e t) :
    (∫ ω, (∑ t, M.eps ω t * mktVol M X ω t) /
      (∑ s, mktVol M X ω s) ∂M.P) = M.mu := by
  haveI : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  let G : Fin T → (Fin T → ℝ) → ℝ :=
    fun t e => M.vol (X e t) (e t) / ∑ s, M.vol (X e s) (e s)
  have hGmeas : ∀ t, Measurable (G t) := by
    intro t
    dsimp [G]
    fun_prop
  have hv : ∀ ω t, 0 < mktVol M X ω t :=
    fun ω t => hvpos _ _ (hXnn _ (heta_pos ω) t) (heta_pos ω t)
  have hvs : ∀ ω, 0 < ∑ t, mktVol M X ω t := fun ω =>
    Finset.sum_pos (fun t _ => hv ω t) Finset.univ_nonempty
  have hg0 : ∀ t ω, 0 ≤ G t (M.eta ω) :=
    fun t ω => div_nonneg (hv ω t).le (hvs ω).le
  have hgb : ∀ t ω, |G t (M.eta ω)| ≤ 1 := by
    intro t ω
    rw [abs_of_nonneg (hg0 t ω)]
    exact (div_le_one (hvs ω)).mpr
      (Finset.single_le_sum (fun s _ => (hv ω s).le) (Finset.mem_univ t))
  have hgs : ∀ ω, ∑ t, G t (M.eta ω) = 1 := by
    intro ω
    dsimp [G]
    rw [← Finset.sum_div]
    exact div_self (hvs ω).ne'
  have hGint : ∀ t, Integrable (fun ω => G t (M.eta ω)) M.P := by
    intro t
    exact Integrable.of_bound ((hGmeas t).comp heta).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hgb t ω)
  have hprod : ∀ t, Integrable (fun ω => G t (M.eta ω) * M.eps ω t) M.P := by
    intro t
    exact (heps_int t).bdd_mul ((hGmeas t).comp heta).aestronglyMeasurable (c := 1)
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hgb t ω)
  have hterm : ∀ t, (∫ ω, G t (M.eta ω) * M.eps ω t ∂M.P) =
      M.mu * ∫ ω, G t (M.eta ω) ∂M.P := by
    intro t
    have hGm : StronglyMeasurable[etaAlg M] (fun ω => G t (M.eta ω)) :=
      ((hGmeas t).comp (comap_measurable M.eta)).stronglyMeasurable
    have hpull := condExp_mul_of_stronglyMeasurable_left (μ := M.P)
      hGm (hprod t) (heps_int t)
    calc
      (∫ ω, G t (M.eta ω) * M.eps ω t ∂M.P) =
          ∫ ω, M.P[(fun ω => G t (M.eta ω)) * (fun ω => M.eps ω t) | etaAlg M] ω ∂M.P := by
        rw [integral_condExp heta.comap_le]
        rfl
      _ = ∫ ω, G t (M.eta ω) * M.mu ∂M.P := by
        apply integral_congr_ae
        filter_upwards [hpull, hcond t] with ω hω hcω
        rw [hω, Pi.mul_apply, hcω]
      _ = M.mu * ∫ ω, G t (M.eta ω) ∂M.P := by
        rw [integral_mul_const, mul_comm]
  have heq : ∀ ω, (∑ t, M.eps ω t * mktVol M X ω t) / (∑ s, mktVol M X ω s) =
      ∑ t, G t (M.eta ω) * M.eps ω t := by
    intro ω
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t _
    dsimp [G, mktVol]
    ring
  simp_rw [heq]
  rw [integral_finsetSum _ (fun t _ => hprod t)]
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun t _ => hGint t)]
  simp_rw [hgs]
  simp
