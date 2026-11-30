-- Prove2me | solution 1 for GlobalTheory.exists_finite_flat_spec_of_quasiFinite_of_henselian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:26:29.233575+00:00
-- url     : https://prove2.me/submissions/0378623c-f74d-4721-b13d-7210406a71ea

import Mathlib
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinitePartLePreimageOfClosedFibreSubset
import Definitions.hex_0c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteFlatQuasiSection
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_finitePartMap_id
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_2e.hex_6b.Thm_P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.finitePartMap_id
attribute [local simp] P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (S : Type) [CommRing S] [HenselianLocalRing S] (Y : Scheme.{0}) (f : Y ⟶ Spec (.of S))
      [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [LocallyQuasiFinite f] [Flat f],
      (∃ y : Y, f y = IsLocalRing.closedPoint S) → ∃ (A : Type) (_ : CommRing A) (_ : Algebra S A),
        Module.Finite S A ∧ Module.Flat S A ∧ Nontrivial A ∧
          ∃ h : Spec (.of A) ⟶ Y, h ≫ f = Spec.map (CommRingCat.ofHom (algebraMap S A)) := by
  intro S _ _ Y f _ _ _ _ _ ⟨y, hy⟩
  let F := finitePart f
  have hyF : y ∈ F := mem_finitePart_of_eq_closedPoint f y hy
  have hfin : IsFinite (F.ι ≫ f) := isFinite_finitePart f
  have : IsAffine F.toScheme := isAffine_of_isAffineHom (F.ι ≫ f)
  let g : Spec Γ(F.toScheme, ⊤) ⟶ Spec (.of S) := F.toScheme.isoSpec.inv ≫ F.ι ≫ f
  obtain ⟨φ, hφ⟩ := Spec.map_surjective g
  letI : Algebra S Γ(F.toScheme, ⊤) := φ.hom.toAlgebra
  have hφ' : CommRingCat.ofHom (algebraMap S Γ(F.toScheme, ⊤)) = φ := rfl
  have hgfin : IsFinite g := by dsimp [g]; infer_instance
  have hgfl : Flat g := by dsimp [g]; infer_instance
  refine ⟨Γ(F.toScheme, ⊤), inferInstance, inferInstance, ?_, ?_, ?_, F.toScheme.isoSpec.inv ≫ F.ι, ?_⟩
  · rw [← hφ, IsFinite.SpecMap_iff] at hgfin
    exact RingHom.finite_algebraMap.1 hgfin
  · rw [← hφ, Flat.SpecMap_iff] at hgfl
    exact RingHom.flat_algebraMap_iff.1 hgfl
  · have : Nonempty F.toScheme := ⟨⟨y, hyF⟩⟩
    let x : Spec Γ(F.toScheme, ⊤) := F.toScheme.isoSpec.hom ⟨y, hyF⟩
    have hp : x.asIdeal.IsPrime := x.isPrime
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    exact hp.ne_top (Subsingleton.elim _ _)
  · rw [hφ', hφ]
    simp [g]
end GlobalTheory
