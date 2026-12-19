-- Prove2me | solution 1 for LinearSAT.reference_models
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-19T13:06:16.739944+00:00
-- url     : https://prove2.me/submissions/0fdcd3f9-c17f-432e-9fdc-a3aa07fa0370

import Definitions.hex_16.hex_1d.Def_LinearSAT_Models

open LinearSAT.Models

private theorem simulates_refl (F : Clock) : Simulates F F := by
  refine ⟨1, Nat.zero_lt_one, ?_, ?_⟩
  · intro x t b h
    simpa [Nat.one_mul] using h
  · intro x t b h
    exact ⟨t, h⟩

private theorem tm_exec_mono (M : AtlasA.TM) (x : AtlasA.Bits) (oracle : Nat → Bool) :
    ∀ (t u : Nat) (s : AtlasA.Config M) (r : AtlasA.Result),
      t ≤ u → M.exec x oracle t s = some r → M.exec x oracle u s = some r
  | 0, _, _, _, _, h => by simp [AtlasA.TM.exec] at h
  | t + 1, u, s, r, hle, h => by
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hle' : t ≤ u' := Nat.le_of_succ_le_succ hle
    dsimp only [AtlasA.TM.exec] at h ⊢
    cases hsel : M.table s.q (AtlasA.symbolAt x s.p) (fun i => s.tape i (s.head i)) with
    | one op =>
      simp only [hsel] at h ⊢
      cases op with
      | halt yes => exact h
      | step q idir write move emit =>
        exact tm_exec_mono M x oracle t u' _ r hle' h
    | two a b =>
      simp only [hsel] at h ⊢
      cases hpick : oracle s.trail.length <;> simp only [hpick] at h ⊢
      · cases a with
        | halt yes => exact h
        | step q idir write move emit =>
          exact tm_exec_mono M x oracle t u' _ r hle' h
      · cases b with
        | halt yes => exact h
        | step q idir write move emit =>
          exact tm_exec_mono M x oracle t u' _ r hle' h

private theorem ram_run_mono {w : Nat} (p : AtlasA.RAM.Program) :
    ∀ (t u : Nat) (s : AtlasA.RAM.State w) (res : Bool × List Nat),
      t ≤ u →
      AtlasA.RAM.run p t (fun _ => 0) s = some res →
      AtlasA.RAM.run p u (fun _ => 0) s = some res
  | 0, _, _, _, _, h => by simp [AtlasA.RAM.run] at h
  | t + 1, u, s, res, hle, h => by
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hle' : t ≤ u' := Nat.le_of_succ_le_succ hle
    dsimp only [AtlasA.RAM.run] at h ⊢
    cases hst : AtlasA.RAM.step p s with
    | halt b =>
      simpa [hst] using h
    | go s' =>
      simp only [hst] at h ⊢
      exact ram_run_mono p t u' s' res hle' h
    | draw f =>
      simp only [hst] at h ⊢
      exact ram_run_mono p t u' (f 0) res hle' h

private theorem local_run_mono (R : LocalRule) (x : AtlasA.Bits) :
    ∀ (t u : Nat) (s : Store) (b : Bool),
      t ≤ u → R.run x t s = some b → R.run x u s = some b
  | 0, _, _, _, _, h => by simp [LocalRule.run] at h
  | t + 1, u, s, b, hle, h => by
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hle' : t ≤ u' := Nat.le_of_succ_le_succ hle
    dsimp only [LocalRule.run] at h ⊢
    cases htk : R.tick x s with
    | inl ans =>
      simpa [htk] using h
    | inr s' =>
      simp only [htk] at h ⊢
      exact local_run_mono R x t u' s' b hle' h

private theorem stable_of_reference {F : Clock} (h : Reference F) : Stable F := by
  cases h with
  | tape M _ =>
    refine ⟨fun x => rfl, fun x t u b hle ht => ?_⟩
    simp only [tapeClock, Option.map_eq_some_iff] at ht ⊢
    rcases ht with ⟨r, hr, rfl⟩
    exact ⟨r, tm_exec_mono M x (fun _ => false) t u (AtlasA.initial M) r hle hr, rfl⟩
  | ram M =>
    refine ⟨fun x => rfl, fun x t u b hle ht => ?_⟩
    simp only [ramClock, LinearSAT.Machine.exec, Option.map_eq_some_iff] at ht ⊢
    rcases ht with ⟨res, hres, rfl⟩
    exact ⟨res, ram_run_mono M.prog t u (M.start x) res hle hres, rfl⟩
  | bounded R =>
    refine ⟨fun x => rfl, fun x t u b hle ht => ?_⟩
    exact local_run_mono R x t u ⟨[], fun _ => []⟩ b hle ht

theorem solution (F : Clock) (h : Reference F) :
    Admissible (LinearSAT.Models.singleton F) := by
  intro _
  exact ⟨stable_of_reference h, F, h, simulates_refl F⟩
