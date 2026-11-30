-- Prove2me | solution 1 for GlobalTheory.ExpUnique.exists_realLinear_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:06:28.315515+00:00
-- url     : https://prove2.me/submissions/e4b20af8-8554-412c-9b19-33df2a847abf

import Mathlib
import Definitions.hex_b4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueRealLinearOfEventuallyAddModDiscrete
import Definitions.hex_29.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsInvariantNatLengthLattice
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_84.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ObjMapUniqueOfIsDominant
import Definitions.hex_1c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExpEqOfPeriodsOfMarking
import Theorems.hex_4b.hex_00.Thm_GlobalTheory_ExpUnique_hom_zero
import Theorems.hex_4b.hex_80.Thm_GlobalTheory_ExpUnique_hom_sub
import Theorems.hex_50.hex_45.Thm_GlobalTheory_ExpUnique_hom_eq_iff
import Theorems.hex_b1.hex_3f.Thm_GlobalTheory_ExpUnique_isClosed_of_closed_near_zero
import Theorems.hex_94.hex_a9.Thm_GlobalTheory_existsUnique_realLinear_lift
import Theorems.hex_35.hex_62.Thm_GlobalTheory_isDiscrete_ker_mkQ
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set
open GlobalTheory GlobalTheory.ExpUnique
namespace GlobalTheory.ExpUnique
theorem _root_.solution {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ] {Q : Type*} [Group Q] {e e' : V → Q}
    (he : ∀ z w, e (z + w) = e z * e w) (he' : ∀ z w, e' (z + w) = e' z * e' w) (hs : Function.Surjective e)
    (hk : ∀ z, e z = 1 ↔ z ∈ Λ)
    (hc : ∀ᶠ p : V × V in 𝓝 0, p ∈ closure {p : V × V | e' p.1 = e p.2} → e' p.1 = e p.2) :
    ∃ h : V →L[ℝ] V, ∀ z, e (h z) = e' z := by
  have hiff : ∀ z w, e z = e w ↔ Λ.mkQ z = Λ.mkQ w := fun z w =>
    (hom_eq_iff he (Λ := Λ) hk z w).trans (Submodule.Quotient.eq Λ).symm
  choose s hs using fun z => hs (e' z)
  let Γ : AddSubgroup (V × V) :=
    { carrier := {p | e' p.1 = e p.2}
      zero_mem' := (hom_zero he').trans (hom_zero he).symm
      add_mem' := fun {a b} (ha : _ = _) (hb : _ = _) => by
        show e' (a.1 + b.1) = e (a.2 + b.2)
        rw [he, he', ha, hb]
      neg_mem' := fun {a} (ha : _ = _) => by
        show e' (-a.1) = e (-a.2)
        rw [← zero_sub, ← zero_sub a.2, hom_sub he, hom_sub he', ha, hom_zero he, hom_zero he'] }
  have hΓ : IsClosed (Γ : Set (V × V)) := isClosed_of_closed_near_zero Γ hc
  let Φ : V →+ V ⧸ Λ := AddMonoidHom.mk' (fun z => Λ.mkQ (s z)) fun a b => by
    rw [← map_add, ← hiff, he, hs, hs, hs, he']
  have : CompactSpace (V ⧸ Λ) := ⟨by
    rw [← Λ.mkQ_surjective.range_eq]
    exact IsZLattice.isCompact_range_of_periodic Λ _ Λ.isOpenQuotientMap_mkQ.continuous fun z w hw => by
      rw [map_add, Submodule.mkQ_apply Λ w, (Submodule.Quotient.mk_eq_zero Λ).2 hw, add_zero]⟩
  have hG : IsClosed {p : V × (V ⧸ Λ) | Φ p.1 = p.2} := by
    rw [← (IsOpenQuotientMap.id.prodMap Λ.isOpenQuotientMap_mkQ).isQuotientMap.isClosed_preimage]
    convert hΓ using 1
    ext p
    show Λ.mkQ (s p.1) = Λ.mkQ p.2 ↔ e' p.1 = e p.2
    rw [← hiff, hs]
  have hΦ : Continuous Φ := continuous_iff_isClosed.2 fun C hC => by
    convert isClosedMap_fst_of_compactSpace _ (hG.inter (hC.preimage continuous_snd)) using 1
    ext z
    exact ⟨fun hz => ⟨(z, Φ z), ⟨rfl, hz⟩, rfl⟩, by
      rintro ⟨p, ⟨h1, h2⟩, rfl⟩
      show Φ p.1 ∈ C
      rw [h1]
      exact h2⟩
  obtain ⟨h, hh, -⟩ := existsUnique_realLinear_lift (ex := Φ) (isDiscrete_ker_mkQ Λ) (Λ.isOpenMap_mkQ.nhds_le 0)
    hΦ.continuousAt
  exact ⟨h, fun z => ((hiff _ _).2 (hh z)).trans (hs z)⟩
end GlobalTheory.ExpUnique
