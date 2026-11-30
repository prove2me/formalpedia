-- Prove2me | solution 1 for GlobalTheory.Mass.Genus.mk_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:37:39.535671+00:00
-- url     : https://prove2.me/submissions/8ec03cd5-0011-4450-8f3a-bb47c169eb0e

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_84.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapApply
import Definitions.hex_f1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryTranspose
import Definitions.hex_ab.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EpsMemLatSIff
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryMassLatticeEqGenusMass
import Theorems.hex_22.hex_ec.Thm_Formalism_UG_Final_HermBridgeSurj
import Theorems.hex_18.hex_3f.Thm_Formalism_UG_P_class_injective_of_span_recovery
import Theorems.hex_63.hex_17.Thm_Formalism_UG_P_global_lattice_equiv_holds
import Theorems.hex_25.hex_5a.Thm_Formalism_UG_P_integral_adele_approximation_holds
import Theorems.hex_cc.hex_32.Thm_Formalism_UG_P_span_recovery_of_integral_adelic_approx
import Theorems.hex_50.hex_b3.Thm_Formalism_UG_P_unitary_isometry_lattice_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P Formalism.UG.CS
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Genus
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
local notation "𝓛" => latS (F := F) (FiniteAdeleRing (𝓞 F) F) 𝒮
variable {σ : E →ₐ[F] E} (hs : ∀ e, (σ : E →+* E) ((σ : E →+* E) e) = e) {J : Matrix (Fin n) (Fin n) E}
  {Λ : Submodule (𝓞 E) (Fin n → E)}
local notation "Γ" => Subgroup.subgroupOf (ratPts σ J 𝔸) (UPts σ J 𝔸)
local notation "𝒦" => Subgroup.subgroupOf (levelAfL σ J Λ) (UPts σ J 𝔸)
namespace GlobalTheory.Mass.Genus
theorem _root_.solution (hΛ : Module.Finite (𝓞 E) Λ) (hsp : Submodule.span E (Λ : Set (Fin n → E)) = ⊤)
    (g g' : UPts σ J 𝔸) :
    letI := starOfInv (σ : E →+* E) hs
    DoubleCoset.mk Γ 𝒦 g = DoubleCoset.mk Γ 𝒦 g' ↔
      ∃ u ∈ Formalism.HermitianLatticesTheory.isom (formJ (σ : E →+* E) hs J 1),
        Formalism.HermitianLatticesTheory.gmap u (globLat (g : GL (Fin n) 𝒜) Λ) = globLat (g' : GL (Fin n) 𝒜) Λ := by
  letI := starOfInv (σ : E →+* E) hs
  constructor
  · intro h
    obtain ⟨c, ⟨γ, hγ, e⟩, k, hk, rfl⟩ := (DoubleCoset.eq _ _ _ _).1 h
    refine ⟨glEquiv γ, (unitary_isometry_lattice_holds E _ hs (Fin n) J 1 one_ne_zero (map_one _) _).1 hγ, ?_⟩
    rw [← global_lattice_equiv_holds F E (Fin n) Λ γ g k hk.2, e]
    rfl
  · rintro ⟨u, hu, e⟩
    obtain ⟨γ, rfl⟩ := Formalism.UG.Final.HermBridgeSurj E (Fin n) _ u hu
    exact (class_injective_of_span_recovery (span_recovery_of_integral_adelic_approx integral_adele_approximation_holds) global_lattice_equiv_holds F E (Fin n) σ J Λ hΛ hsp g' g γ
      ((unitary_isometry_lattice_holds E _ hs (Fin n) J 1 one_ne_zero (map_one _) _).2 hu) e.symm).symm
end GlobalTheory.Mass.Genus
