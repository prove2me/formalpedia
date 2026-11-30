-- Prove2me | solution 1 for CrystallineSemistableComparison.P.res_semilinear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:15:09.058194+00:00
-- url     : https://prove2.me/submissions/04456eac-56e8-4521-bf26-2fcfe5afca23

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison.CechClassBoundaries
namespace CrystallineSemistableComparison.P
theorem _root_.solution : ∀ {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {K : Cx.{w} R} {L : Cx.{w'} R'} (φ : Cx.Hom K L σ) {M : Type w''} [AddCommGroup M] [Module R M] {M' : Type t} [AddCommGroup M'] [Module R' M'] (ε : M →ₗ[R] K.X 0) (ε' : M' →ₗ[R'] L.X 0) (a : M →ₛₗ[σ] M') (s : R), Function.Bijective a → (∀ n, Function.Bijective (φ.f n)) → (∀ x, φ.f 0 (ε x) = ε' (a x)) → (K.ResUpTo s ε ↔ L.ResUpTo (σ s) ε') := by
  intro R R' _ _ σ K L φ M _ _ M' _ _ ε ε' a s ha hφ hc
  have inj : ∀ n (x : K.X n), φ.f n x = 0 ↔ x = 0 := fun n x => map_eq_zero_iff _ (hφ n).1
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨fun x' => ?_, fun x' hx => ?_, fun y' hy => ?_, fun n y' hy => ?_⟩
    · obtain ⟨x, rfl⟩ := ha.2 x'
      rw [← hc, φ.comm, h0, map_zero]
    · obtain ⟨x, rfl⟩ := ha.2 x'
      rw [← hc, inj] at hx
      rw [← map_smulₛₗ, h1 x hx, map_zero]
    · obtain ⟨y, rfl⟩ := (hφ 0).2 y'
      rw [φ.comm, inj] at hy
      obtain ⟨x, hx⟩ := h2 y hy
      exact ⟨a x, by rw [← hc, hx, map_smulₛₗ]⟩
    · obtain ⟨y, rfl⟩ := (hφ (n + 1)).2 y'
      rw [φ.comm, inj] at hy
      obtain ⟨u, hu⟩ := h3 n y hy
      exact ⟨φ.f n u, by rw [φ.comm, hu, map_smulₛₗ]⟩
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨fun x => ?_, fun x hx => ?_, fun y hy => ?_, fun n y hy => ?_⟩
    · rw [← inj, ← φ.comm, hc, h0]
    · have e : ε' (a x) = 0 := by rw [← hc, hx, map_zero]
      have e2 := h1 _ e
      rw [← map_smulₛₗ, map_eq_zero_iff _ ha.1] at e2
      exact e2
    · have hy' : L.d 0 (φ.f 0 y) = 0 := by rw [φ.comm, hy, map_zero]
      obtain ⟨x', hx'⟩ := h2 _ hy'
      obtain ⟨x, rfl⟩ := ha.2 x'
      refine ⟨x, (hφ 0).1 ?_⟩
      rw [hc, hx', map_smulₛₗ]
    · have hy' : L.d (n + 1) (φ.f (n + 1) y) = 0 := by rw [φ.comm, hy, map_zero]
      obtain ⟨u', hu'⟩ := h3 n _ hy'
      obtain ⟨u, rfl⟩ := (hφ n).2 u'
      refine ⟨u, (hφ (n + 1)).1 ?_⟩
      rw [← φ.comm, hu', map_smulₛₗ]
end CrystallineSemistableComparison.P
