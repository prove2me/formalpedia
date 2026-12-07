-- Prove2me | solution 1 for UpperTheory.V.Pa.B2.arLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:31:11.570647+00:00
-- url     : https://prove2.me/submissions/08abf414-750f-47c7-b0c9-8ba50ef1e631

import Definitions.hex_ad.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_ObstructionBoundFromDuality
import Definitions.hex_f5.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_ScalQuot
import Definitions.hex_c3.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_H2RightExactModLOfH3Subsingleton
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_a9.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_CardOfAddEquiv
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_5b.hex_4e.Thm_GlobalTheory_Published_CohDimTwoGlobal_of_nsmul
import Theorems.hex_44.hex_ac.Thm_GlobalTheory_Published_CohDimTwoLocal_of_nsmul
import Theorems.hex_5d.hex_75.Thm_GlobalTheory_Published_cohDimTwoLocal_of_localFiniteness
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_43.hex_34.Thm_UpperTheory_V_Pa_B2_H2_right_exact_mod_l_of_H3_subsingleton
import Theorems.hex_37.hex_94.Thm_UpperTheory_V_Pa_B2_scal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.Pa.B2
private theorem UpperTheory.V.Pa.B2.card_of_addEquiv {X Y : Type} {_ : Add X} {_ : Add Y} (e : X ≃+ Y) :
    Nat.card X = Nat.card Y ∧ (Finite Y → Finite X) :=
  ⟨Nat.card_congr e.toEquiv, fun _ => Finite.of_injective e e.injective⟩
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.Pa.B2
namespace UpperTheory.V.Pa.B2
theorem _root_.solution :
    CohP → ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (B : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 F)), IsPlaceOver B v → FinH l (Dec (F := F) B) ∧ SecondCohomologyRightExactModL l (Dec (F := F) B) ∧ ((((l : ℕ) : 𝓞 F) ∈ v.asIdeal → LocE l (Dec (F := F) B) (locDeg v)) ∧ (((l : ℕ) : 𝓞 F) ∉ v.asIdeal → LocE l (Dec (F := F) B) 0)) := by
  intro hP F Ω _ _ _ _ _ l _ B v hB
  have key : ∀ (A : Type) [CommRing A] (M : FRep A (Dec (F := F) B)), (∀ m : M.X, l • m = 0) →
      (Finite (H1 M.ρ) ∧ Finite (H2 M.ρ)) ∧
      ((((l : ℕ) : 𝓞 F) ∈ v.asIdeal →
        Nat.card (H1 M.ρ) = Nat.card (H0 M.ρ) * Nat.card (H2 M.ρ) * Nat.card M.X ^ locDeg v) ∧
       (((l : ℕ) : 𝓞 F) ∉ v.asIdeal →
        Nat.card (H1 M.ρ) = Nat.card (H0 M.ρ) * Nat.card (H2 M.ρ) * Nat.card M.X ^ 0)) := by
    intro A _ M hl
    letI : Module (ZMod (l ^ 1)) M.X := AddCommGroup.zmodModule (fun m => by rw [pow_one]; exact hl m)
    obtain ⟨hc, ⟨e0⟩, ⟨e1, -⟩, ⟨e2, -⟩⟩ := scal A _ M (l ^ 1)
    have hf := hP.lf F Ω l 1 M.X B (GlobalTheory.Published.zmodRep (l ^ 1) M.ρ) v one_pos hB hc
    have he := hP.le F Ω l 1 M.X B (GlobalTheory.Published.zmodRep (l ^ 1) M.ρ) v one_pos hB hc
    have c0 : Nat.card (H0 M.ρ) = Nat.card (H0 (GlobalTheory.Published.zmodRep (l ^ 1) M.ρ)) :=
      (card_of_addEquiv e0).1
    have c1 : Nat.card (H1 M.ρ) = Nat.card (H1 (GlobalTheory.Published.zmodRep (l ^ 1) M.ρ)) :=
      (card_of_addEquiv e1).1
    have c2 : Nat.card (H2 M.ρ) = Nat.card (H2 (GlobalTheory.Published.zmodRep (l ^ 1) M.ρ)) :=
      (card_of_addEquiv e2).1
    rw [c0, c1, c2, pow_zero, mul_one]
    have f1 : Finite (H1 M.ρ) := (card_of_addEquiv e1).2 hf.2.1
    have f2 : Finite (H2 M.ρ) := (card_of_addEquiv e2).2 hf.2.2.1
    exact ⟨⟨f1, f2⟩, he⟩
  refine ⟨fun A _ M hl => (key A M hl).1, H2_right_exact_mod_l_of_H3_subsingleton l _ fun A _ M hl => ?_,
    fun h A _ M hl => (key A M hl).2.1 h, fun h A _ M hl => (key A M hl).2.2 h⟩
  exact (GlobalTheory.Published.cohDimTwoLocal_of_localFiniteness hP.lf).of_nsmul l 1
    (fun m => by rw [pow_one]; exact hl m) M.ρ hB M.cont 3 le_rfl
end UpperTheory.V.Pa.B2
