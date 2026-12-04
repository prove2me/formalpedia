-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.LemmaDSkeleton_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:07:38.921735+00:00
-- url     : https://prove2.me/submissions/3b9eae88-66fd-443d-8495-9dc41aa9f9c5

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_39.hex_d0.Thm_Formalism_CohomologicalDescent_Symmetrization_generators_satisfy_gl_relations
import Theorems.hex_9f.hex_b7.Thm_Formalism_CohomologicalDescent_Symmetrization_toSym_surjective
import Theorems.hex_13.hex_dc.Thm_Formalism_CohomologicalDescent_Symmetrization_iota_sub_smul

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
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (hCo : CoeffOps) (hXL : XLattice) (hXW : XWeight) (hIW : IotaWeight) (hBD : BetaDominant)
    (hAL : ActLattice) (hIQ : IntegralQuotient) (hIM : IotaMu) (hAS : ActSpec) : LemmaDSkeleton := by
  intro O K V P R I _ _ _ _ _ _ _ _ _ _ _ _ S n wO nabL DelL Mt χ Dn xi lam l e i' hw hstab hinj h3a hdiv h3b hdom heL
    ν hν z hzν hznab
  obtain ⟨c, hc1, hc2, hc3, hc4⟩ := hCo O K R P S.W S.EW (generators_satisfy_gl_relations S) n
  set c' : Fin n → Module.End O (Sym (R × P) n → S.W) := fun a => (c a).restrictScalars O with hc'
  have hcomm : ∀ a b, Commute (c' a) (c' b) := by
    intro a b
    refine LinearMap.ext fun y => ?_
    exact congrArg (fun T : Module.End K (Sym (R × P) n → S.W) => T y) (hc2 a b).eq
  have hχ : ∀ τ a, ∀ y ∈ Mt τ, c' a y = χ τ a • y := by
    intro τ a y hy
    obtain ⟨z', rfl⟩ := toSym_surjective (k := K) y
    change c a (toSym K z') = _
    rw [hc1, h3a τ a z' hy]
  obtain ⟨Q, hQ, hQD⟩ := hIQ O K (Sym (R × P) n → S.W) I n c' hcomm Mt χ hχ Dn hdiv wO
  set AAS : Module.End K (Sym (R × P) n → S.W) :=
    S.w ^ n • (1 : Module.End K (Sym (R × P) n → S.W)) + ∑ a : Fin n, S.w ^ a.val • c a with hAAS
  have hid : ∀ y, (wO ^ n • (1 : Module.End O (Sym (R × P) n → S.W)) + ∑ a : Fin n, wO ^ a.val • c' a) y = AAS y := by
    intro y
    simp only [hAAS, hc', LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, LinearMap.sum_apply,
      LinearMap.coe_restrictScalars, hw, ← map_pow, algebraMap_smul]
  set y0 := toSym K (AA K S.EW n S.w z) with hy0
  have hy0i : ∀ m, S.iota n (S.mu n z) m = ((y0 m : S.W) : V) := fun m => hIM K V P R S n z m
  let L : Sym (R × P) n → Submodule O S.W := fun m =>
    nabL ⊓ ((S.wt (ν + beta m)).comap S.W.subtype).restrictScalars O
  have hLmem : ∀ m (u : S.W), u ∈ L m ↔ u ∈ nabL ∧ (u : V) ∈ S.wt (ν + beta m) := by
    intro m u
    simp [L]
  have hy0L : ∀ m, y0 m ∈ L m := by
    intro m
    rw [hLmem]
    constructor
    · obtain ⟨u, hu, hu'⟩ := hznab m
      rw [hy0i] at hu'
      rw [Subtype.ext hu']; exact hu
    · rw [← hy0i]; exact hIW K V P R S n ν _ m hzν
  have hLx : ∀ (j : Fin n) (z' : Tens R P S.W n), (∀ g, z' g ∈ L (cont g)) → ∀ g, xJM K S.EW j z' g ∈ L (cont g) := by
    intro j z' hz' g
    rw [hLmem]
    exact ⟨hXL O K R P S.W S.EW nabL hstab n j z' (fun g => ((hLmem _ _).1 (hz' g)).1) g,
      hXW K V P R S n ν j z' (fun g => ((hLmem _ _).1 (hz' g)).2) g⟩
  have hQL : ∀ y : Sym (R × P) n → S.W, (∀ m, y m ∈ L m) → ∀ m, Q y m ∈ L m := by
    refine Algebra.adjoin_induction (p := fun T _ => ∀ y : Sym (R × P) n → S.W, (∀ m, y m ∈ L m) → ∀ m, T y m ∈ L m)
      ?_ ?_ ?_ ?_ hQ
    · rintro _ ⟨a, rfl⟩ y hy m
      exact hc4 L hLx a y hy m
    · intro r y hy m
      rw [Module.algebraMap_end_apply]
      exact (L m).smul_mem r (hy m)
    · intro T1 T2 _ _ h1 h2 y hy m
      exact (L m).add_mem (h1 y hy m) (h2 y hy m)
    · intro T1 T2 _ _ h1 h2 y hy m
      exact h1 (T2 y) (h2 y hy) m
  set y1 := Q y0 with hy1
  have hy1L := hQL y0 hy0L
  have hy2 : ∀ m, (l ^ e • y1) m ∈ DelL := by
    intro m
    obtain ⟨ha, hb⟩ := (hLmem _ _).1 (hy1L m)
    refine heL (ν + beta m) ?_ (y1 m) ha hb
    have h0 := hBD P R xi hdom n m
    have : lam - (ν + beta m) = (lam - ν) - beta m := by abel
    rw [this, map_sub]
    linarith
  obtain ⟨z1, hz1⟩ := toSym_surjective (k := K) (l ^ e • y1)
  have hmem : S.mu n z1 ∈ S.DeltaN n DelL := by
    rw [← (hAS K V P R S n).2 z1, hz1]
    exact hAL O K V P R S n DelL _ hy2
  set r : K := algebraMap O K (l ^ e * Dn.eval wO) with hr
  have hAy : AAS (l ^ e • y1) = r • y0 := by
    rw [← algebraMap_smul K (l ^ e) y1, map_smul, ← hid y1, ← hQD y0 (h3b z), ← algebraMap_smul K (Dn.eval wO) y0,
      smul_smul, hr, map_mul]
  have hzero : S.mu n (z1 - r • z) = 0 := by
    apply hinj
    intro m
    rw [map_sub, map_smul, iota_sub_smul, hIM K V P R S n z1 m, hc3, hz1, hAy, hy0i]
    simp
  rw [map_sub, map_smul, sub_eq_zero] at hzero
  rw [← algebraMap_smul K, ← hr, ← hzero]
  exact hmem
end Formalism.CohomologicalDescent.Symmetrization
