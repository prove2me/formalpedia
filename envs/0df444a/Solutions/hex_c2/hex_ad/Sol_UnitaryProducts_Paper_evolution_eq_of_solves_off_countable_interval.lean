-- Prove2me | solution 1 for UnitaryProducts.Paper.evolution_eq_of_solves_off_countable_interval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:40:09.678206+00:00
-- url     : https://prove2.me/submissions/99dac75b-55ac-46f8-8445-69c7ff367a85

module
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
public import Definitions.hex_57.hex_73.Def_UnitaryProducts_Prose_ShiftedEvolution
public import Theorems.hex_ea.hex_3d.Thm_UnitaryProducts_evolution_eq_of_solves_off_countable
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self


section
@[expose] public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set
noncomputable section
namespace UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
private theorem continuousOn_translate {U : ℝ → 𝕄} {a b : ℝ}
    (hU : ContinuousOn U (Icc a b)) (c : ℝ) :
    ContinuousOn (fun t ↦ U (t + c)) (Icc (a - c) (b - c)) :=
  hU.comp (continuous_id.add continuous_const).continuousOn fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
private theorem schrodinger_translate {H U : ℝ → 𝕄} {a b c t : ℝ}
    (hd : HasDerivWithinAt U (-I • (H (t + c) * U (t + c))) (Icc a b) (t + c)) :
    HasDerivWithinAt (fun x ↦ U (x + c)) (-I • (H (t + c) * U (t + c)))
      (Icc (a - c) (b - c)) t := by
  have hm : MapsTo (fun x : ℝ ↦ x + c) (Icc (a - c) (b - c)) (Icc a b) :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ((hd.scomp t ((hasDerivAt_id t).add_const c).hasDerivWithinAt hm).congr
    (fun x _ ↦ rfl) rfl).congr_deriv ?_
  rw [one_smul]
end UnitaryProducts.Paper
end
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution {H U V : ℝ → 𝕄} {a b : ℝ}
    (S R : Set ℝ) (hS : S.Countable) (hR : R.Countable)
    (hH : ∀ t ∈ Icc a b, (H t).IsHermitian)
    (hUc : ContinuousOn U (Icc a b)) (hVc : ContinuousOn V (Icc a b))
    (hUa : U a = 1) (hVa : V a = 1)
    (hU : ∀ t ∈ Ioo a b, t ∉ S →
      HasDerivWithinAt U (-I • (H t * U t)) (Icc a b) t)
    (hV : ∀ t ∈ Ioo a b, t ∉ R →
      HasDerivWithinAt V (-I • (H t * V t)) (Icc a b) t) :
    EqOn U V (Icc a b) := by
  have hH0 : ∀ t ∈ Icc (0 : ℝ) (b - a), (H (t + a)).IsHermitian :=
    fun t ht ↦ hH (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hUc0 : ContinuousOn (fun t ↦ U (t + a)) (Icc 0 (b - a)) := by
    simpa only [sub_self] using continuousOn_translate hUc a
  have hVc0 : ContinuousOn (fun t ↦ V (t + a)) (Icc 0 (b - a)) := by
    simpa only [sub_self] using continuousOn_translate hVc a
  have hU0 : ∀ t ∈ Ioo (0 : ℝ) (b - a), t ∉ (fun x : ℝ ↦ x - a) '' S →
      HasDerivWithinAt (fun x ↦ U (x + a)) (-I • (H (t + a) * U (t + a)))
        (Icc 0 (b - a)) t := by
    intro t ht hnot
    have hnot' : t + a ∉ S := fun hs ↦ hnot ⟨t + a, hs, by ring⟩
    simpa only [sub_self] using schrodinger_translate
      (hU (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩ hnot')
  have hV0 : ∀ t ∈ Ioo (0 : ℝ) (b - a), t ∉ (fun x : ℝ ↦ x - a) '' R →
      HasDerivWithinAt (fun x ↦ V (x + a)) (-I • (H (t + a) * V (t + a)))
        (Icc 0 (b - a)) t := by
    intro t ht hnot
    have hnot' : t + a ∉ R := fun hs ↦ hnot ⟨t + a, hs, by ring⟩
    simpa only [sub_self] using schrodinger_translate
      (hV (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩ hnot')
  have h := UnitaryProducts.evolution_eq_of_solves_off_countable
    ((fun x : ℝ ↦ x - a) '' S) ((fun x : ℝ ↦ x - a) '' R) (hS.image _) (hR.image _)
    hH0 hUc0 hVc0 (by simpa only [zero_add] using hUa)
    (by simpa only [zero_add] using hVa) hU0 hV0
  intro t ht
  simpa only [sub_add_cancel] using h (x := t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
end UnitaryProducts.Paper
