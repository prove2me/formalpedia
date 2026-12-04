-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.family_conj_H_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:54:59.571919+00:00
-- url     : https://prove2.me/submissions/6ef2c27b-806c-46f4-812b-18bd22e545da

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_57.hex_02.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FamilyGivesConjugateLieData
import Definitions.hex_dd.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FamilyHodgeLatticeData
import Theorems.hex_5c.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Fam_conj_family
import Theorems.hex_79.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Fam_hodge_family
import Theorems.hex_11.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Fam_imLat_transH_eq
import Theorems.hex_31.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Fam_isBun_colLat
import Theorems.hex_5d.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Fam_isBun_imLat
import Theorems.hex_1e.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Fam_locSplit
import Theorems.hex_f7.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Fam_mem_imLat
import Theorems.hex_6c.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Fam_rhoH_mem_stdH
import Theorems.hex_c8.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_Conj_rhoH_fst
import Theorems.hex_b3.hex_a0.Thm_GlobalTheory_CompanionTheory_Ar_Conj_rhoH_inr
import Theorems.hex_3f.hex_1e.Thm_GlobalTheory_T_alpha_beta_isomorphism_transport
import Theorems.hex_2b.hex_93.Thm_GlobalTheory_T_alpha_equivariant_frobenius
import Theorems.hex_0f.hex_93.Thm_GlobalTheory_T_beta_equivariant_frobenius
import Theorems.hex_b9.hex_54.Thm_GlobalTheory_T_formal_group_action_ring_hom
import Theorems.hex_c5.hex_e5.Thm_GlobalTheory_T_formal_hermitian_action_pairing
import Theorems.hex_5e.hex_57.Thm_GlobalTheory_T_formal_isomorphism_transport


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory.CompanionTheory.Ar.Conj.Fam GlobalTheory.CompanionTheory.Ar.Crv.Inhab
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution : ∀ (K : Type) [Field K] (C : ACurve K) (p : ℕ) [Fact p.Prime] [CharP K p]
    (d : ℕ) (O : Type) [CommRing O] [StarRing O] (F : Family C p d O), Nonempty C.I →
    ∃ D : ConjData C p O d, (∀ a, D.ρH a = rhoH F.B a) ∧
      ∀ i, D.H i = imLat C i (transH (F.φ i) (F.ψ i) (F.lam i)) := by
  intro K _ C p _ _ d O _ _ F hI
  obtain ⟨ρ, hρ⟩ := GlobalTheory.T.formal_group_action_ring_hom K d O F.B
  obtain ⟨⟨ρH, hρH⟩, -, -⟩ := GlobalTheory.T.formal_hermitian_action_pairing K d O F.B
  have iso := fun i => GlobalTheory.T.formal_isomorphism_transport K d O F.B (F.BK i) (F.φ i) (F.ψ i) (F.lam i) (F.iso i)
  have h₁ := fun i => (iso i).1
  have h₂ := fun i => (iso i).2.1
  have hT := fun i => (iso i).2.2.1
  have hc := fun i => (iso i).2.2.2.2.1
  have good : ∀ i, (∀ a b, C.v i (lin (F.φ i) 1 a b) ≤ 1 ∧ C.v i (lin (F.ψ i) 1 a b) ≤ 1 ∧
      C.v i (bil (F.lam i) 1 1 a b) ≤ 1) → IntM C i (lin (F.φ i) 1) ∧ IntM C i (lin (F.ψ i) 1) ∧
        IntM C i (bil (F.lam i) 1 1) := fun i h =>
    ⟨fun a b => (h a b).1, fun a b => (h a b).2.1, fun a b => (h a b).2.2⟩
  have hiso := fun i => GlobalTheory.T.alpha_beta_isomorphism_transport K p d O F.B (F.BK i) (F.φ i) (F.ψ i) (F.lam i) (F.iso i)
  refine ⟨{ lie := fun i => colLat C i (lin (F.φ i) 1)
            H := fun i => imLat C i (transH (F.φ i) (F.ψ i) (F.lam i))
            lie_bun := isBun_colLat C _ _ h₁ h₂ (F.ae.subset fun i hi h => hi ?_)
            H_bun := isBun_imLat C _ hT (F.ae.subset fun i hi h => hi ?_)
            ρ := ρ
            ρH := ρH
            ρH_hom := fun a i x hx => ?_
            ρH_fst := fun a y => ?_
            ρH_inr := fun a φ => ?_
            hodge := hodge_family C _ _ _ h₁ h₂
            α := alpha F.B p
            β := beta F.B p
            conj := conj_family C p hI _ _ h₁ h₂ _ hT _ _ _ _ (fun i u => (hiso i).1 u)
              (fun i y => (hiso i).2 y) (fun i => locSplit C F i)
            α_act := fun a u => ?_
            β_act := fun a y => ?_ }, hρH, fun _ => rfl⟩
  · exact ⟨(good i h).1, (good i h).2.1⟩
  · obtain ⟨g₁, g₂, g₃⟩ := good i h
    exact imLat_transH_eq C (h₁ i) (h₂ i) g₁ g₂ g₃
  · obtain ⟨w, hw, rfl⟩ := (mem_imLat C).1 hx
    rw [hρH]
    refine (mem_imLat C).2 ⟨rhoH (F.BK i) a w, rhoH_mem_stdH C i (F.Bi i) (F.BK i) (F.mapK i) a hw, ?_⟩
    exact (LinearMap.congr_fun (hc i a) w).symm
  · rw [hρH, rhoH_fst, hρ]
  · rw [hρH, rhoH_inr, hρ]
  · rw [hρ, hρH]
    exact GlobalTheory.T.alpha_equivariant_frobenius K p d O F.B a u
  · rw [hρ, hρH]
    exact GlobalTheory.T.beta_equivariant_frobenius K p d O F.B a y
end GlobalTheory.CompanionTheory.Ar.Flat
