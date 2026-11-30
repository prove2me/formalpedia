-- Prove2me | solution 1 for LevelTowerAlt.exists_retraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:45:56.77373+00:00
-- url     : https://prove2.me/submissions/5a0d8800-f2c9-4c7c-83b1-6eede5681797

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_3e.hex_1d.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_CommGroupMulMulEqMulInvMulMulMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open LevelTowerAlt
namespace LevelTowerAlt
theorem _root_.solution {R M : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module.Free R M] (N : Submodule R M)
    (hs : ∀ (x : M) (n : R), n ≠ 0 → n • x ∈ N → x ∈ N) :
    ∃ (k : ℕ) (i : Fin k → M) (φ : Fin k → M →ₗ[R] R), (∀ b, i b ∈ N) ∧ (∀ x ∈ N, x = ∑ b, φ b x • i b) ∧
      ∀ a b, φ a (i b) = if b = a then 1 else 0 := by
  classical
  haveI : NoZeroSMulDivisors R (M ⧸ N) := by
    refine ⟨fun {c} {q} hcq => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hcq
      exact (Submodule.Quotient.mk_eq_zero N).2 (hs x c hc hcq)
  haveI : Module.Free R (M ⧸ N) := Module.free_of_finite_type_torsion_free'
  haveI : Module.Finite R N := Module.Finite.of_injective N.subtype Subtype.val_injective
  haveI : Module.Free R N := Module.free_of_finite_type_torsion_free'
  obtain ⟨g, hg⟩ := Module.projective_lifting_property N.mkQ (LinearMap.id) (Submodule.mkQ_surjective N)
  have hq : ∀ x : M, x - g (N.mkQ x) ∈ N := by
    intro x
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.mkQ_apply]
    have := LinearMap.congr_fun hg (Submodule.Quotient.mk x)
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply] at this
    rw [this, sub_self]
  let p : M →ₗ[R] N := LinearMap.codRestrict N (LinearMap.id - g ∘ₗ N.mkQ) (fun x => by simpa using hq x)
  have hp : ∀ x (hx : x ∈ N), p x = ⟨x, hx⟩ := by
    intro x hx
    apply Subtype.ext
    simp [p, (Submodule.Quotient.mk_eq_zero N).2 hx]
  let e := Module.finBasis R N
  refine ⟨Module.finrank R N, fun b => (e b : M), fun b => e.coord b ∘ₗ p, fun b => (e b).2, ?_, ?_⟩
  · intro x hx
    have h2 := congrArg Subtype.val (e.sum_repr ⟨x, hx⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    simp only [LinearMap.comp_apply, hp x hx, Module.Basis.coord_apply]
    exact h2.symm
  · intro a b
    simp only [LinearMap.comp_apply, hp _ (e b).2, Subtype.coe_eta, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
end LevelTowerAlt
