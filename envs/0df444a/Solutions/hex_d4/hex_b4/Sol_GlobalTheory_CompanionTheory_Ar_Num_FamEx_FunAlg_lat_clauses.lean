-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg.lat_clauses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:56:56.253904+00:00
-- url     : https://prove2.me/submissions/d86a0ab3-d4cf-478b-9f21-626b6bc1321d

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_e2.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeOfFiniteProjective
import Definitions.hex_ae.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MulMemSqOfSmulEqZero
import Theorems.hex_b3.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_FunAlg_isBaseChange_of_sandwich
import Theorems.hex_64.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_locFree_of_projective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω) {T W : Type} [CommGroup T]
namespace GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg
theorem _root_.solution [Finite T] [Fintype W] {A : Subalgebra R (T → R)} (hA : IsHopfOrder A)
    (toN : W → T) (fromN : T → W) (hft : ∀ a, fromN (toN a) = a)
    (hst : ∀ f ∈ A, (fun t => f (toN (fromN t))) ∈ A) (c : R) (hc : (c : Ω) ≠ 0)
    (hfull : ∀ f : T → R, c • f ∈ A) (M : AddSubgroup (W → Ω))
    (hM : ∀ g, g ∈ M ↔ ∃ f ∈ A, ∀ a, ((f (toN a) : R) : Ω) = g a) :
    LocFree R (Fintype.card W) M ∧ M ≤ stdLat R W ∧ (∀ h ∈ stdLat R W, (c : Ω) • h ∈ M) ∧
      (1 : W → Ω) ∈ M := by
  classical
  let Ms : Submodule R (W → Ω) := (Subalgebra.toSubmodule A).map (resMap R toN)
  have hMs : ∀ g, g ∈ Ms ↔ g ∈ M := by
    intro g
    rw [hM]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f, hf, fun a => rfl⟩
    · rintro ⟨f, hf, h⟩
      exact ⟨f, hf, funext h⟩
  have hle : ∀ g ∈ M, ∀ a, g a ∈ R := by
    intro g hg a
    obtain ⟨f, -, h⟩ := (hM g).1 hg
    rw [← h a]
    exact (f (toN a)).2
  have h3 : ∀ h : W → Ω, (∀ a, h a ∈ R) → (c : Ω) • h ∈ M := by
    intro h hh
    refine (hM _).2 ⟨c • fun t => ⟨h (fromN t), hh _⟩, hfull _, fun a => ?_⟩
    simp [hft, Subalgebra.smul_def]
  have hpm : ∀ g, g ∈ stdLat R W ↔ ∀ a, g a ∈ R := by
    intro g
    simp [stdLat, AddSubgroup.mem_pi]
  refine ⟨?_, fun g hg => (hpm g).2 (hle g hg), fun h hh => h3 h ((hpm h).1 hh),
    (hM _).2 ⟨1, A.one_mem, fun a => rfl⟩⟩
  haveI := hA.finite
  haveI := hA.projective
  haveI : Module.Finite R (Subalgebra.toSubmodule A) := hA.finite
  have hfin : Module.Finite R Ms := Module.Finite.map _ _
  let s : A →ₗ[R] Ms := ((resMap R toN).comp A.val.toLinearMap).codRestrict Ms fun f => ⟨f.1, f.2, rfl⟩
  have hi : ∀ g : Ms, (fun t => (⟨(g : W → Ω) (fromN t), hle _ ((hMs _).1 g.2) _⟩ : R)) ∈ A := by
    rintro ⟨g, hg⟩
    obtain ⟨f, hf, h⟩ := (hM g).1 ((hMs g).1 hg)
    convert hst f hf using 1
    ext t
    simp [h]
  let i : Ms →ₗ[R] A :=
    { toFun := fun g => ⟨_, hi g⟩
      map_add' := fun _ _ => by
        apply Subtype.ext; ext t; rfl
      map_smul' := fun _ _ => by
        apply Subtype.ext; ext t; rfl }
  have hsi : s.comp i = LinearMap.id := by
    ext g a
    simp [s, i, resMap, hft]
  have hproj : Module.Projective R Ms := Module.Projective.of_split i s hsi
  have hbc : IsBaseChange Ω Ms.subtype := isBaseChange_of_sandwich R Ms c hc
    (fun g hg => hle g ((hMs g).1 hg)) fun g hg => (hMs _).2 (h3 g hg)
  have := LocFreeProj.locFree_of_projective R (Fintype.card W) Ms hfin hproj
    (Module.finrank_fintype_fun_eq_card Ω) hbc
  have hMeq : Ms.toAddSubgroup = M := by
    ext g
    exact hMs g
  rwa [hMeq] at this
end GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg
