-- Prove2me | solution 1 for Moise.homeo_real_straighten_interval
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T15:29:23.52107+00:00
-- url     : https://prove2.me/submissions/af89042e-cc85-41b4-b427-40a6fbc8a827

import Mathlib
set_option autoImplicit false

namespace Moise

noncomputable def extG (g : unitInterval → ℝ) (s : ℝ) : ℝ :=
  g (Set.projIcc (0:ℝ) 1 zero_le_one s) + (s - (Set.projIcc (0:ℝ) 1 zero_le_one s : ℝ))

lemma extG_cont (g : unitInterval → ℝ) (hg : Continuous g) : Continuous (extG g) := by
  unfold extG
  have hp : Continuous (fun s : ℝ => Set.projIcc (0:ℝ) 1 zero_le_one s) := continuous_projIcc
  exact (hg.comp hp).add (continuous_id.sub (continuous_subtype_val.comp hp))

lemma proj_val (s : ℝ) : (Set.projIcc (0:ℝ) 1 zero_le_one s : ℝ) = max 0 (min 1 s) := rfl

lemma h_mono (s t : ℝ) (hst : s ≤ t) :
    s - max 0 (min 1 s) ≤ t - max 0 (min 1 t) := by
  simp only [max_def, min_def]
  split_ifs <;> linarith

lemma extG_mono (g : unitInterval → ℝ) (hg : StrictMono g) : StrictMono (extG g) := by
  intro s t hst
  unfold extG
  have hm : Set.projIcc (0:ℝ) 1 zero_le_one s ≤ Set.projIcc (0:ℝ) 1 zero_le_one t :=
    Set.monotone_projIcc zero_le_one hst.le
  have hh := h_mono s t hst.le
  rw [← proj_val, ← proj_val] at hh
  rcases hm.lt_or_eq with h | h
  · have h1 := hg h
    linarith
  · rw [h]
    rw [h] at hh
    have : (s - (Set.projIcc (0:ℝ) 1 zero_le_one t : ℝ)) < (t - (Set.projIcc (0:ℝ) 1 zero_le_one t : ℝ)) := by linarith
    linarith

lemma extG_surj (g : unitInterval → ℝ) (hg : Continuous g) (hm : StrictMono g) :
    Function.Surjective (extG g) := by
  obtain ⟨M, hM⟩ := (isCompact_univ.image hg).isBounded.exists_norm_le
  have hb : ∀ x, |g x| ≤ M := fun x => by
    have := hM (g x) ⟨x, Set.mem_univ _, rfl⟩
    simpa using this
  have hp1 : ∀ s : ℝ, (Set.projIcc (0:ℝ) 1 zero_le_one s : ℝ) ≤ 1 := fun s => (Set.projIcc _ _ _ s).2.2
  have hp0 : ∀ s : ℝ, 0 ≤ (Set.projIcc (0:ℝ) 1 zero_le_one s : ℝ) := fun s => (Set.projIcc _ _ _ s).2.1
  have lo : ∀ s, s - 1 - M ≤ extG g s := fun s => by
    have := abs_le.1 (hb (Set.projIcc (0:ℝ) 1 zero_le_one s)); have := hp1 s; unfold extG; linarith
  have hi : ∀ s, extG g s ≤ s + M := fun s => by
    have := abs_le.1 (hb (Set.projIcc (0:ℝ) 1 zero_le_one s)); have := hp0 s; unfold extG; linarith
  apply Continuous.surjective (extG_cont g hg)
  · have h1 : Filter.Tendsto (fun s : ℝ => s + (-1 - M)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ _ Filter.tendsto_id
    exact Filter.tendsto_atTop_mono (fun s => by have := lo s; linarith) h1
  · have h1 : Filter.Tendsto (fun s : ℝ => s + M) Filter.atBot Filter.atBot :=
      Filter.tendsto_atBot_add_const_right _ _ Filter.tendsto_id
    exact Filter.tendsto_atBot_mono hi h1

lemma main_incr (g : unitInterval → ℝ) (hg : Continuous g) (hm : StrictMono g) :
    ∃ φ : ℝ ≃ₜ ℝ, ∀ t, φ (g t) = (t : ℝ) := by
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective _ (extG_mono g hm) (extG_surj g hg hm)
  refine ⟨e.symm.toHomeomorph, fun t => ?_⟩
  have h : e (t : ℝ) = g t := by
    show extG g (t : ℝ) = g t
    unfold extG
    have : Set.projIcc (0:ℝ) 1 zero_le_one (t : ℝ) = t := Set.projIcc_val _ _
    rw [this]; simp
  show e.symm (g t) = t
  rw [← h]; simp

end Moise

theorem solution
    (g : unitInterval → ℝ) (hg : Continuous g) (hinj : Function.Injective g) :
    ∃ φ : ℝ ≃ₜ ℝ, ∀ t, φ (g t) = (t : ℝ) := by
  rcases hg.strictMono_of_inj hinj with h | h
  · exact Moise.main_incr g hg h
  · obtain ⟨φ, hφ⟩ := Moise.main_incr (fun t => g (unitInterval.symm t)) (hg.comp unitInterval.continuous_symm)
      (fun a b hab => h (by simpa using hab))
    refine ⟨φ.trans (Homeomorph.subLeft (1:ℝ)), fun t => ?_⟩
    have := hφ (unitInterval.symm t)
    simp only [unitInterval.symm_symm, unitInterval.coe_symm_eq] at this
    show 1 - φ (g t) = t
    rw [this]; ring
