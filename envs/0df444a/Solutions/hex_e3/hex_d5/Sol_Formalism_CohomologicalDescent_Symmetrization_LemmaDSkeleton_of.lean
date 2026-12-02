-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.LemmaDSkeleton_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T06:48:58.371846+00:00
-- url     : https://prove2.me/submissions/8d8e8ec8-0786-401d-af22-3eb41e755c16

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_39.hex_d0.Thm_Formalism_CohomologicalDescent_Symmetrization_generators_satisfy_gl_relations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
theorem cont_surj_aux {ι : Type} {n : ℕ} (m : Sym ι n) : ∃ g : Fin n → ι, cont g = m := by
  obtain ⟨⟨l⟩, hs⟩ := m
  have hl : l.length = n := by simpa using hs
  subst hl
  refine ⟨l.get, ?_⟩
  apply Subtype.ext
  simp [cont, Fin.univ_val_map]

theorem toSym_single_aux {kk ι MM : Type} [CommRing kk] [AddCommGroup MM] [Module kk MM]
    [Fintype ι] [DecidableEq ι] {n : ℕ} (g : Fin n → ι) (u : MM) :
    toSym kk (Pi.single g u : (Fin n → ι) → MM) = Pi.single (cont g) u := by
  funext m
  simp only [toSym, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.proj_apply]
  by_cases h : cont g = m
  · subst h; rw [Finset.sum_eq_single g]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro hg; simp at hg
  · rw [Finset.sum_eq_zero]
    · simp [Pi.single_apply, Ne.symm h]
    · intro b hb; simp at hb; have : b ≠ g := by rintro rfl; exact h hb
      simp [Pi.single_apply, this]
theorem solution (hCo : CoeffOps) (hXL : XLattice) (hXW : XWeight) (hIW : IotaWeight) (hBD : BetaDominant)
    (hAL : ActLattice) (hIQ : IntegralQuotient) (hIM : IotaMu) (hAS : ActSpec) : LemmaDSkeleton := by
  intro O K V P R I _ _ _ _ _ _ _ _ _ _ _ _ S n wO nabL DelL Mt χ Dn xi lam l e i' hw hnab hinj heig hdiv
    hAAmem hxi hDel ν hν z hzν hzι
  obtain ⟨c, hc1, hc2, hc3, hc4⟩ := hCo O K R P S.W S.EW (generators_satisfy_gl_relations S) n
  choose rep hrep using fun m : Sym (R × P) n => cont_surj_aux m
  have hsurj : ∀ y : Sym (R × P) n → S.W, toSym K (∑ m, Pi.single (rep m) (y m) : Tens R P S.W n) = y := by
    intro y; rw [map_sum]; simp_rw [toSym_single_aux, hrep]; exact Finset.univ_sum_single y
  set c' : Fin n → Module.End O (Sym (R × P) n → S.W) := fun a => (c a).restrictScalars O with hc'
  have heig' : ∀ τ a, ∀ m ∈ Mt τ, c' a m = χ τ a • m := by
    intro τ a m hm
    rw [← hsurj m] at hm ⊢
    show c a _ = _
    rw [hc1, heig τ a _ hm]
  obtain ⟨Q, hQ, hQeq⟩ := hIQ O K (Sym (R × P) n → S.W) I n c'
    (fun a b => by
      have := hc2 a b
      exact LinearMap.ext fun y => congrArg (fun T => T y) this.eq)
    Mt χ heig' Dn hdiv wO
  let WL : Sym (R × P) n → Submodule O S.W := fun m =>
    { carrier := {u | u ∈ nabL ∧ ((u : S.W) : V) ∈ S.wt (ν + beta m)}
      add_mem' := fun ha hb => ⟨nabL.add_mem ha.1 hb.1, by
        rw [Submodule.coe_add]; exact (S.wt _).add_mem ha.2 hb.2⟩
      zero_mem' := ⟨nabL.zero_mem, by simp⟩
      smul_mem' := fun r u hu => ⟨nabL.smul_mem r hu.1, by
        rw [Submodule.coe_smul_of_tower, ← algebraMap_smul K r]; exact (S.wt _).smul_mem _ hu.2⟩ }
  have hWL : ∀ m u, u ∈ WL m ↔ u ∈ nabL ∧ ((u : S.W) : V) ∈ S.wt (ν + beta m) := fun m u => Iff.rfl
  let Sr : Subalgebra O (Module.End O (Sym (R × P) n → S.W)) :=
    { carrier := {T | ∀ y : Sym (R × P) n → S.W, (∀ m, y m ∈ WL m) → ∀ m, T y m ∈ WL m}
      mul_mem' := fun hT hU y hy m => hT _ (hU y hy) m
      one_mem' := fun y hy m => hy m
      add_mem' := fun hT hU y hy m => (WL m).add_mem (hT y hy m) (hU y hy m)
      zero_mem' := fun y _ m => (WL m).zero_mem
      algebraMap_mem' := fun r y hy m => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact (WL m).smul_mem r (hy m) }
  have hcSr : ∀ a, c' a ∈ Sr := by
    intro a y hy m
    refine hc4 WL (fun j z hz g => ?_) a y hy m
    rw [hWL]
    exact ⟨hXL O K R P S.W S.EW nabL hnab n j z (fun g => ((hWL _ _).mp (hz g)).1) g,
      hXW K V P R S n ν j z (fun g => ((hWL _ _).mp (hz g)).2) g⟩
  have hQSr : Q ∈ Sr := Algebra.adjoin_le (Set.range_subset_iff.mpr hcSr) hQ
  set y' : Sym (R × P) n → S.W := toSym K (AA K S.EW n S.w z) with hy'
  have hι : ∀ m, S.iota n (S.mu n z) m = ((y' m : S.W) : V) := fun m => hIM K V P R S n z m
  have hy'good : ∀ m, y' m ∈ WL m := by
    intro m
    obtain ⟨u, hu, hue⟩ := hzι m
    have hum : y' m = u := Subtype.ext (by rw [← hι, hue])
    rw [hWL]
    refine ⟨hum ▸ hu, ?_⟩
    rw [← hι]
    exact hIW K V P R S n ν (S.mu n z) m hzν
  set y'' := Q y' with hy''
  have hy''good : ∀ m, y'' m ∈ WL m := hQSr y' hy'good
  have hD : Dn.eval wO • y' = ((wO ^ n • (1 : Module.End O (Sym (R × P) n → S.W)) + ∑ a : Fin n, wO ^ a.val • c' a :
      Module.End O (Sym (R × P) n → S.W)) y'') :=
    hQeq y' (hAAmem z)
  set z'' : Tens R P S.W n := ∑ m, Pi.single (rep m) (y'' m) with hz''def
  have hz'' : toSym K z'' = y'' := hsurj y''
  have hAA'' : toSym K (AA K S.EW n S.w z'') = Dn.eval wO • y' := by
    rw [hc3, hz'', hD]
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.one_apply, hw,
      ← map_pow, algebraMap_smul]
    rfl
  set D' : K := algebraMap O K (Dn.eval wO) with hD'
  have hiota_sub : ∀ (v w : V) m, S.iota n (v - w) m = S.iota n v m - S.iota n w m := by
    intro v w m; simp [HidaSetting.iota, map_sub, smul_sub]
  have hiota_smul : ∀ (t : K) (v : V) m, S.iota n (t • v) m = t • S.iota n v m := by
    intro t v m; simp [HidaSetting.iota, map_smul, smul_comm t]
  have hzero : ∀ m, S.iota n (S.mu n (z'' - D' • z)) m = 0 := by
    intro m
    rw [map_sub, map_smul, hiota_sub, hiota_smul, hIM K V P R S n z'' m, hAA'', hι]
    rw [Pi.smul_apply, Submodule.coe_smul_of_tower, ← algebraMap_smul K, sub_self]
  have hmu'' : S.mu n z'' = D' • S.mu n z := by
    have := hinj _ hzero
    rw [map_sub, map_smul, sub_eq_zero] at this
    exact this
  have hact_smul : ∀ (r : O) (y : Sym (R × P) n → S.W), S.act n (r • y) = r • S.act n y := by
    intro r y
    simp only [HidaSetting.act]
    rw [← algebraMap_smul K r y, map_smul, map_smul, smul_comm, algebraMap_smul]
  have hgoal : (l ^ e * Dn.eval wO) • S.mu n z = S.act n (l ^ e • y'') := by
    rw [hact_smul, ← hz'', (hAS K V P R S n).2, hmu'', mul_smul, hD', algebraMap_smul]
  rw [hgoal]
  refine hAL O K V P R S n DelL (l ^ e • y'') (fun m => ?_)
  have hg := (hWL _ _).mp (hy''good m)
  have hxi' : xi (lam - (ν + beta m)) ≤ i' := by
    have h1 := hBD P R xi hxi n m
    have h2 : xi (lam - (ν + beta m)) = xi (lam - ν) - xi (beta m) := by
      rw [← map_sub]; congr 1; abel
    rw [h2]; linarith
  exact hDel (ν + beta m) hxi' (y'' m) hg.1 hg.2

