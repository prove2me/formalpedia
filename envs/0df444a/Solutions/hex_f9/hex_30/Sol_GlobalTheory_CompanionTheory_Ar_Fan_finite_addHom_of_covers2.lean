-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fan.finite_addHom_of_covers2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T11:37:12.543602+00:00
-- url     : https://prove2.me/submissions/a1a05246-377a-4ab8-ab8b-bb4f1d1242b1

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_dc.hex_85.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_IntEqZeroOfForallTwoPowDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan
theorem zero_lem {X : Type} [AddCommGroup X] [Module.Finite ℤ X] [Module.Free ℤ X]
    {ι : Type} {a : ι → X} (ha : Covers2 a) (d : X →+ X) (hd : ∀ i, d (a i) = 0) : d = 0 := by
  have pow : ∀ (k : ℕ) (y : X), ∃ z : X, d y = ((2 : ℤ) ^ k) • z := by
    intro k
    induction k with
    | zero => intro y; exact ⟨d y, by simp⟩
    | succ k ih =>
      intro y
      obtain ⟨i, x, rfl⟩ := ha y
      obtain ⟨z, hz⟩ := ih x
      refine ⟨z, ?_⟩
      rw [map_add, hd, zero_add, map_add, hz, pow_succ, mul_comm, mul_smul, two_smul]
  ext y
  let b := Module.Free.chooseBasis ℤ X
  simp only [AddMonoidHom.zero_apply]
  apply b.repr.injective
  ext j
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  set c := b.repr (d y) j with hc
  have : ∀ k : ℕ, ((2:ℤ)^k) ∣ c := by
    intro k
    obtain ⟨z, hz⟩ := pow k y
    refine ⟨b.repr z j, ?_⟩
    rw [hc, hz]; simp
  obtain ⟨k, hk⟩ : ∃ k : ℕ, c.natAbs < 2 ^ k := ⟨c.natAbs, Nat.lt_two_pow_self⟩
  have h2 := this k
  have h3 : ((2:ℤ)^k).natAbs ∣ c.natAbs := Int.natAbs_dvd_natAbs.mpr h2
  rw [Int.natAbs_pow] at h3
  simp at h3
  have := Nat.eq_zero_of_dvd_of_lt h3 hk
  omega

theorem solution : ∀ (X : Type) [AddCommGroup X] [Module.Finite ℤ X] [Module.Free ℤ X] (ι : Type)
    [Finite ι] (a : ι → X), Covers2 a → ∀ F : Set X, F.Finite → {f : X →+ X | ∀ i, f (a i) ∈ F}.Finite := by
  intro X _ _ _ ι _ a ha F hF
  have hfin : (Set.pi Set.univ (fun _ : ι => F)).Finite := Set.Finite.pi (fun _ => hF)
  refine Set.Finite.of_injOn (f := fun f : X →+ X => fun i => f (a i)) (s := {f : X →+ X | ∀ i, f (a i) ∈ F})
    (t := Set.pi Set.univ (fun _ : ι => F)) ?_ ?_ hfin
  · intro f hf i _; exact hf i
  · intro f _ g _ h
    exact sub_eq_zero.mp (zero_lem ha (f - g) (fun i => by simp [congrFun h i]))
