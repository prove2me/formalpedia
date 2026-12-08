-- Prove2me | solution 1 for CausalFailureRank.eq_19_monotone
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T14:45:42.722533+00:00
-- url     : https://prove2.me/submissions/129715ab-c92b-4ad0-a771-f11e31bdbbc7

import Definitions.hex_8c.hex_15.Def_CausalFailureRank_G
import Definitions.hex_4e.hex_13.Def_CausalFailureRank_J
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

noncomputable def deterministicTest (I : Instance N q) (i : Fin N) (R : List (I.α i) → Option Bool) :
    LocalTest I i := by
  letI : MeasurableSpace Unit := ⊤
  refine { Ω := Unit, ν := Measure.dirac (), rule := fun _ ys => R ys, measurable_rule := ?_ }
  intro ys a
  by_cases h : R ys = a
  · have H : {s : Unit | R ys = a} = univ := by ext; simp [h]
    rw [H]
    exact MeasurableSet.univ
  · have H : {s : Unit | R ys = a} = ∅ := by ext; simp [h]
    rw [H]
    exact MeasurableSet.empty

theorem alwaysStop_zero {α : Type} (b : Bool) (tape : ℕ → α) :
    stopTime (fun _ => some b) tape = 0 := by
  have H : ∃ n, (some b).isSome := ⟨0,rfl⟩
  unfold stopTime
  rw [dif_pos H]
  have E : Nat.find H = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' H (by simp))
  simp [E]

theorem J_le_penalty (I : Instance N q) (i : Fin N) (t : ℝ) :
    J I i t ≤ ENNReal.ofReal t := by
  unfold J
  refine (iInf_le _ (deterministicTest I i (fun _ => some false))).trans ?_
  have E (u : (deterministicTest I i (fun _ => some false)).Ω × (Bool × (ℕ → I.α i))) :
      stopTime ((deterministicTest I i (fun _ => some false)).rule u.1) u.2.2 = 0 :=
    alwaysStop_zero false u.2.2
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal t) (fun u => ?_)).trans ?_
  · rw [E]
    simp only [ENat.toENNReal_zero,mul_zero,zero_add]
    split <;> simp
  · rw [lintegral_const,measure_univ,mul_one]

end CausalFailureRank
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem J_mono (I : Instance N q) (i : Fin N) : Monotone (J I i) := by
  intro t u h
  unfold J
  apply iInf_mono
  intro τ
  apply lintegral_mono
  intro w
  exact add_le_add_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _) _

theorem J_increment (I : Instance N q) (i : Fin N) {t u : ℝ} (ht : 0 ≤ t) (h : t ≤ u) :
    J I i u ≤ J I i t + ENNReal.ofReal (u-t) := by
  unfold J
  rw [ENNReal.iInf_add]
  apply iInf_mono
  intro τ
  let G (w : τ.Ω × (Bool × (ℕ → I.α i))) :=
    ENNReal.ofReal (I.c i) * (stopTime (τ.rule w.1) w.2.2 : ENNReal) +
        ENNReal.ofReal t * (if decisionOf (τ.rule w.1) w.2.2 = some w.2.1 then 0 else 1)
  let μ := τ.ν.prod (stageLaw I i)
  have R : (∫⁻ w, G w ∂μ) + ENNReal.ofReal (u-t) =
      ∫⁻ w, G w + ENNReal.ofReal (u-t) ∂μ := by
    rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
  change _ ≤ (∫⁻ w, G w ∂μ) + ENNReal.ofReal (u-t)
  rw [R]
  apply lintegral_mono
  intro w
  unfold G
  by_cases hw : decisionOf (τ.rule w.1) w.2.2 = some w.2.1
  · simp [hw]
  · simp only [hw,if_false,mul_one,add_assoc]
    rw [← ENNReal.ofReal_add ht (sub_nonneg.mpr h)]
    rw [show t+(u-t)=u by ring]

theorem J_real_mono (I : Instance N q) (i : Fin N) {t u : ℝ} (h : t ≤ u) :
    (J I i t).toReal ≤ (J I i u).toReal :=
  ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (J_le_penalty I i u)) (J_mono I i h)

theorem J_real_increment (I : Instance N q) (i : Fin N) {t u : ℝ} (ht : 0 ≤ t) (h : t ≤ u) :
    (J I i u).toReal ≤ (J I i t).toReal + (u-t) := by
  have H := J_increment I i ht h
  have E := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (J_le_penalty I i t)
  have H' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨E,ENNReal.ofReal_ne_top⟩) H
  rwa [ENNReal.toReal_add E ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (sub_nonneg.mpr h)] at H'

theorem J_at_zero (I : Instance N q) (i : Fin N) : J I i 0 = 0 := by
  simpa using J_le_penalty I i 0

end CausalFailureRank
end

section
open scoped ENNReal Classical BigOperators
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem G_range (I : Instance N q) (i : ℕ) (R : Finset (Fin q)) (lam : ℝ) (hlam : 0 ≤ lam) :
    0 ≤ G I i R lam ∧ G I i R lam ≤ lam := by
  rw [G.eq_def]
  split
  next h =>
    refine ⟨le_min hlam (add_nonneg (G_range I (i+1) R lam hlam).1 ENNReal.toReal_nonneg),min_le_left _ _⟩
  next h => exact ⟨le_rfl,hlam⟩
termination_by N-i
decreasing_by omega

theorem badCont_le_lam (I : Instance N q) (i : Fin N) (R : Finset (Fin q)) (lam : ℝ) (hlam : 0 ≤ lam) :
    Gb I i R lam ≤ lam := by
  unfold Gb badCont
  split
  next H =>
    obtain ⟨r,hr⟩ := H
    exact (Finset.inf'_le _ hr).trans (G_range I (i.val+1) (R.erase r) lam hlam).2
  next H => exact le_rfl

theorem good_le_bad_of_antitone (I : Instance N q) (i : Fin N) (R : Finset (Fin q)) (lam : ℝ) (hlam : 0 ≤ lam)
    (H : Antitone fun R' : Finset (Fin q) => G I (i.val+1) R' lam) :
    G I (i.val+1) R lam ≤ Gb I i R lam := by
  unfold Gb badCont
  split
  next h => exact Finset.le_inf' _ _ (fun r _ => H (Finset.erase_subset _ _))
  next h => exact (G_range I _ R lam hlam).2

theorem bad_antitone_of_good (I : Instance N q) (i : Fin N) (lam : ℝ) (hlam : 0 ≤ lam)
    (H : Antitone fun R' : Finset (Fin q) => G I (i.val+1) R' lam) :
    Antitone fun R' : Finset (Fin q) => Gb I i R' lam := by
  intro R R' hs
  change Gb I i R' lam ≤ Gb I i R lam
  unfold Gb badCont
  by_cases hn : (I.S i ∩ R).Nonempty
  · have hs' : I.S i ∩ R ⊆ I.S i ∩ R' :=
      fun r hr => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hr).1,hs (Finset.mem_inter.mp hr).2⟩
    have hn' := hn.mono hs'
    rw [dif_pos hn,dif_pos hn']
    apply Finset.le_inf'
    intro r hr
    refine (Finset.inf'_le _ (hs' hr)).trans (H ?_)
    exact Finset.erase_subset_erase _ hs
  · rw [dif_neg hn]
    exact badCont_le_lam I i R' lam hlam

theorem continuation_joint_mono (I : Instance N q) (i : Fin N) {g g' b b' : ℝ}
    (hg : g ≤ g') (hb : b ≤ b') (hgb : g' ≤ b') :
    g+(J I i (b-g)).toReal ≤ g'+(J I i (b'-g')).toReal := by
  have H := J_real_mono I i (sub_le_sub_right hb g)
  have L := J_real_increment I i (sub_nonneg.mpr hgb) (sub_le_sub_left hg b')
  linarith

theorem G_antitone (I : Instance N q) (i : ℕ) (lam : ℝ) (hlam : 0 ≤ lam) :
    Antitone fun R : Finset (Fin q) => G I i R lam := by
  intro R R' hs
  change G I i R' lam ≤ G I i R lam
  by_cases hi : i < N
  · let j : Fin N := ⟨i,hi⟩
    have H := G_antitone I (i+1) lam hlam
    have Gg := H hs
    have Gc := bad_antitone_of_good I j lam hlam H hs
    have hGoodBad := good_le_bad_of_antitone I j R lam hlam H
    rw [G.eq_def I i R' lam,G.eq_def I i R lam,dif_pos hi,dif_pos hi]
    apply min_le_min le_rfl
    exact continuation_joint_mono I j Gg Gc hGoodBad
  · rw [G.eq_def I i R' lam,G.eq_def I i R lam,dif_neg hi,dif_neg hi]
termination_by N-i
decreasing_by omega

theorem G_Gb_range (I : Instance N q) (i : Fin N) (R : Finset (Fin q)) (lam : ℝ) (hlam : 0 ≤ lam) :
    0 ≤ G I (i.val+1) R lam ∧ G I (i.val+1) R lam ≤ Gb I i R lam ∧ Gb I i R lam ≤ lam :=
  ⟨(G_range I _ R lam hlam).1,good_le_bad_of_antitone I i R lam hlam (G_antitone I _ lam hlam),
    badCont_le_lam I i R lam hlam⟩

end CausalFailureRank
end

section
open MeasureTheory CausalFailureRank
open scoped ENNReal
set_option autoImplicit false
variable {N q : ℕ}
theorem solution (I : Instance N q) (i : Fin N) (R : Finset (Fin q)) (lam : ℝ) (hlam : 0 < lam) :
    0 ≤ G I (i.val + 1) R lam ∧ G I (i.val + 1) R lam ≤ Gb I i R lam ∧ Gb I i R lam ≤ lam := by
  exact G_Gb_range I i R lam hlam.le
end
