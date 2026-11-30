-- Prove2me | solution 1 for GlobalTheory.CuspRep.LocEx.exists_irred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:57:25.765279+00:00
-- url     : https://prove2.me/submissions/4bc14ad7-021e-4a0f-a1fa-f6c51568345e

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_a2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfCharInfCharOfCommute
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Theorems.hex_19.hex_fe.Thm_GlobalTheory_CuspRep_LocEx_mem_fix
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep Matrix GlobalTheory.PRep GlobalTheory.Published
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.LocEx
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable [TopologicalSpace G] [IsTopologicalGroup G]
omit [IsTopologicalGroup G]
namespace GlobalTheory.CuspRep.LocEx
theorem _root_.solution {ρ : Representation ℂ G V} (hρ : IsSmooth ρ) {K : Subgroup G} (hK : IsOpen (K : Set G))
    (h2 : ∀ W : Submodule ℂ V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W ⊓ fixed ρ K = ⊥ → W = ⊥)
    (U : Submodule ℂ V) (hU : ∀ g, ∀ v ∈ U, ρ g v ∈ U) (h0 : U ≠ ⊥)
    (hfin : ∀ K' : Subgroup G, IsOpen (K' : Set G) → FiniteDimensional ℂ ↥(U ⊓ fixed ρ K')) :
    ∃ σ : SmIrr G, (∃ f : σ.V →ₗ[ℂ] V, f ≠ 0 ∧ ∀ g v, f (σ.ρ g v) = ρ g (f v)) ∧ IsAdmissible σ.ρ := by
  let S : Set (Submodule ℂ V) := {W | W ≤ U ∧ (∀ g, ∀ v ∈ W, ρ g v ∈ W) ∧ W ≠ ⊥}
  obtain ⟨W, ⟨hWU, hW, hW0⟩, hmin⟩ := (measure fun W : Submodule ℂ V => Module.finrank ℂ ↥(W ⊓ fixed ρ K)).wf.has_min S
    ⟨U, le_rfl, hU, h0⟩
  let X : Submodule ℂ V := InfSet.sInf {Y | (∀ g, ∀ v ∈ Y, ρ g v ∈ Y) ∧ W ⊓ fixed ρ K ≤ Y}
  have hX : ∀ g, ∀ v ∈ X, ρ g v ∈ X := fun g v hv =>
    Submodule.mem_sInf.2 fun Y hY => hY.1 g v (Submodule.mem_sInf.1 hv Y hY)
  have hXW : X ≤ W := sInf_le ⟨hW, inf_le_left⟩
  have hX0 : X ≠ ⊥ := fun e => hW0 (h2 W hW (le_bot_iff.1 (e ▸ le_sInf fun Y hY => hY.2)))
  have hsm : IsSmooth (sub ρ X hX) := fun v => by
    convert hρ v.1 using 1
    ext k
    exact Subtype.ext_iff
  have : Nontrivial X := Submodule.nontrivial_iff_ne_bot.2 hX0
  refine ⟨⟨X, sub ρ X hX, hsm, (isIrreducible_iff _).2 ⟨this, fun Y hY => ?_⟩⟩,
    ⟨X.subtype, fun e => hX0 ?_, fun _ _ => rfl⟩, hsm, fun K' hK' _ => ?_⟩
  · have hi := Submodule.map_injective_of_injective X.injective_subtype
    have hs : ∀ g, ∀ v ∈ Y.map X.subtype, ρ g v ∈ Y.map X.subtype := by
      rintro g _ ⟨v, hv, rfl⟩
      exact ⟨_, hY g v hv, rfl⟩
    refine or_iff_not_imp_left.2 fun hY0 => hi ?_
    have hle := (Submodule.map_subtype_le X Y).trans hXW
    have h3 := hmin _ ⟨hle.trans hWU, hs, fun e => hY0 (hi (e.trans (Submodule.map_bot _).symm))⟩
    have := hfin K hK
    have : FiniteDimensional ℂ ↥(W ⊓ fixed ρ K) := Submodule.finiteDimensional_of_le (inf_le_inf_right _ hWU)
    have h4 := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right (fixed ρ K) hle) (not_lt.1 h3)
    rw [Submodule.map_subtype_top]
    exact le_antisymm (Submodule.map_subtype_le X Y) (sInf_le ⟨hs, h4 ▸ inf_le_left⟩)
  · rw [← X.range_subtype, e, LinearMap.range_zero]
  · have := hfin K' hK'
    refine FiniteDimensional.of_injective ((X.subtype ∘ₗ (fixed (sub ρ X hX) K').subtype).codRestrict
      (U ⊓ fixed ρ K') fun v => ⟨hWU (hXW v.1.2), mem_fix.2 fun k hk => congrArg Subtype.val (mem_fix.1 v.2 k hk)⟩)
      fun v v' e => Subtype.ext (Subtype.ext (by have e' := congrArg Subtype.val e; exact e'))
end GlobalTheory.CuspRep.LocEx
