-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.TranslateEq.exists_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:13:33.085345+00:00
-- url     : https://prove2.me/submissions/251c260a-e64b-49e0-8c52-581dcdbc2e53

import Mathlib
import Definitions.hex_96.hex_56.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NonemptyEquivOfCardHom
import Definitions.hex_b7.hex_3f.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_TensorOrderReduction
import Definitions.hex_9f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionMultiplicative
import Definitions.hex_c5.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderValueEval
import Definitions.hex_7a.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionField
import Definitions.hex_5f.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsTensorOrderOfCover
import Theorems.hex_8e.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_valAt_mul
import Theorems.hex_3a.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_valAt_res
import Theorems.hex_c1.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_BT_ValEmb_valAt_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.TensorOrderReduction
open scoped TensorProduct
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
namespace GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
theorem _root_.solution {C : Type} [CommRing C] (V : (Spec (CommRingCat.of C)).Opens) (s : Γ(Spec (CommRingCat.of C), V))
    (p : Spec (CommRingCat.of C)) (hp : p ∈ V) :
    ∃ u a : C, u ∉ p.asIdeal ∧ ∀ (K : Type) [Field K] (ρ : C →+* K), (ρ u = 0 → ρ a = 0) ∧ (ρ u ≠ 0 →
      ∃ h : ⊤ ≤ (Spec.map (CommRingCat.ofHom ρ)) ⁻¹ᵁ V, valAt (Spec.map (CommRingCat.ofHom ρ)) V h s * ρ u = ρ a) := by
  have hU := isAffineOpen_top (Spec (CommRingCat.of C))
  obtain ⟨f, hf, hpf⟩ := hU.exists_basicOpen_le ⟨p, hp⟩ trivial
  obtain ⟨u, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of C)).inv).2 f
  haveI := hU.isLocalization_basicOpen ((Scheme.ΓSpecIso (CommRingCat.of C)).inv u)
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj ((Scheme.ΓSpecIso (CommRingCat.of C)).inv u)
    ((Spec (CommRingCat.of C)).presheaf.map (homOfLE hf).op s)
  obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of C)).inv).2 a
  have hmem : ∀ q : Spec (CommRingCat.of C), q ∈ (Spec (CommRingCat.of C)).basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of C)).inv u) ↔ u ∉ q.asIdeal := fun q => by
    rw [basicOpen_eq_of_affine]
    rfl
  refine ⟨u ^ (n + 1), a * u, fun h => (hmem p).1 hpf (p.isPrime.mem_of_pow_mem _ h), fun K _ ρ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [map_pow] at h
    rw [map_mul, pow_eq_zero_iff (Nat.succ_ne_zero n) |>.1 h, mul_zero]
  · have hu : ρ u ≠ 0 := fun h0 => h (by rw [map_pow, h0, zero_pow (Nat.succ_ne_zero n)])
    have hb : ⊤ ≤ (Spec.map (CommRingCat.ofHom ρ)) ⁻¹ᵁ (Spec (CommRingCat.of C)).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of C)).inv u) := fun q _ => (hmem _).2 fun hq => by
      have hq' : ρ u ∈ PrimeSpectrum.asIdeal q := hq
      rw [@Ideal.eq_bot_of_prime K _ (PrimeSpectrum.asIdeal q) (PrimeSpectrum.isPrime q)] at hq'
      exact hu hq'
    have hV : ⊤ ≤ (Spec.map (CommRingCat.ofHom ρ)) ⁻¹ᵁ V := fun q hq => hf (hb hq)
    refine ⟨hV, ?_⟩
    have hv : ∀ c : C, valAt (Spec.map (CommRingCat.ofHom ρ)) _ hb
        (algebraMap Γ(Spec (CommRingCat.of C), ⊤) _ ((Scheme.ΓSpecIso (CommRingCat.of C)).inv c)) = ρ c := fun c =>
      (valAt_res _ le_top hb le_top _).trans
        (ValEmb.valAt_pull (𝟙 _) (Spec.map (CommRingCat.ofHom ρ)) ρ (Category.comp_id _) c)
    have e := congrArg (valAt (Spec.map (CommRingCat.ofHom ρ)) _ hb) ha
    rw [valAt_mul, valAt_res _ hf hb hV, ← map_pow, ← map_pow, hv, hv] at e
    rw [pow_succ, map_mul, map_mul, ← _root_.mul_assoc, e]
end GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
