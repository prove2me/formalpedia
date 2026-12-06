-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Close.geClosed_of_statement
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:17:02.097782+00:00
-- url     : https://prove2.me/submissions/fa666ad3-d8a8-4c32-b733-35c649c4fe0c

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_85.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedImmersionPullbackKernelSup
import Definitions.hex_96.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullbackOfKernelSup
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_73.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeClosedOfStatement
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_CompanionTheory_GE_Close_exists_ideal_of_statement
import Theorems.hex_51.hex_cf.Thm_GlobalTheory_CompanionTheory_GE_Close_ideal_ker_thick
import Theorems.hex_28.hex_74.Thm_GlobalTheory_CompanionTheory_GE_Close_isClosedImmersion_thick
import Theorems.hex_7f.hex_3c.Thm_GlobalTheory_CompanionTheory_GE_Close_subOf_eq_powSub
import Theorems.hex_48.hex_56.Thm_GlobalTheory_CompanionTheory_GE_Close_thickMap_fst
import Theorems.hex_0c.hex_d6.Thm_GlobalTheory_CompanionTheory_GE_PbKer_isPullback_of_ker_eq_sup
import Theorems.hex_0e.hex_13.Thm_GlobalTheory_CompanionTheory_GE_ker_inter_eq_sup
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE MonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening GlobalTheory.QCoh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Close
variable {X : Scheme.{0}}
theorem solution :
    (∀ (R : Type) [CommRing R] [IsNoetherianRing R] (I : Ideal R), IsAdicComplete I R →
      ∀ (X : Scheme.{0}) [X.Over (Spec (.of R))] [IsSeparated (X ↘ Spec (.of R))]
        [LocallyOfFiniteType (X ↘ Spec (.of R))] [QuasiCompact (X ↘ Spec (.of R))],
        Statement I (⊥ : X.IdealSheafData)) → GEClosed := by
  intro H R _ _ I hI P hsep hlft hqc C i β hi hβ hprop
  letI : P.left.Over (Spec (.of R)) := ⟨P.hom⟩
  have hf : (P.left ↘ Spec (.of R)) = P.hom := rfl
  haveI : IsSeparated (P.left ↘ Spec (.of R)) := hsep
  haveI : LocallyOfFiniteType (P.left ↘ Spec (.of R)) := hlft
  haveI : QuasiCompact (P.left ↘ Spec (.of R)) := hqc
  have hthick : ∀ e, IsClosedImmersion (thick R I e) := isClosedImmersion_thick I
  let pr : ∀ e, (thickObj R I e P).left ⟶ P.left := fun e => pullback.fst P.hom (thick R I e)
  haveI hpr : ∀ e, IsClosedImmersion (pr e) := fun e => by
    have := hthick e
    change IsClosedImmersion (pullback.fst P.hom (thick R I e))
    infer_instance
  have hmapfst : ∀ e, thickMap R I e P ≫ pr (e + 1) = pr e := fun e => thickMap_fst I e P
  haveI hmap : ∀ e, IsClosedImmersion (thickMap R I e P) := fun e => by
    have : IsClosedImmersion (thickMap R I e P ≫ pr (e + 1)) := by
      rw [hmapfst]; exact hpr e
    exact IsClosedImmersion.of_comp_isClosedImmersion _ (pr (e + 1))
  haveI := hi
  let c : ∀ e, C e ⟶ P.left := fun e => i e ≫ pr e
  haveI hc : ∀ e, IsClosedImmersion (c e) := fun e => inferInstance
  let J : ℕ → P.left.IdealSheafData := fun e => (c e).ker
  let Q : ℕ → P.left.IdealSheafData := fun e => (pr e).ker
  have hQ : ∀ e, subOf (Q e) = powSub I (𝟙_ P.left.Modules) (e + 1) := fun e =>
    subOf_eq_powSub I (Q e) (e + 1) (fun U => ideal_ker_thick I e U)
  have hJQ : ∀ e, Q e ≤ J e := fun e => Scheme.Hom.le_ker_comp _ _
  have hsucc : ∀ e, J e = J (e + 1) ⊔ Q e := by
    intro e
    have h := ker_inter_eq_sup (pr (e + 1)) (i (e + 1)) (thickMap R I e P) (β e) (i e) (hβ e)
    rw [hmapfst] at h
    have h2 : (β e ≫ i (e + 1)) ≫ pr (e + 1) = c e := by
      rw [(hβ e).w, Category.assoc, hmapfst]
    rw [h2] at h
    exact h
  have hprop0 : IsProper ((J 0).subschemeι ≫ (P.left ↘ Spec (.of R))) := by
    let u : (J 0).subscheme ⟶ C 0 := IsClosedImmersion.lift (c 0) (J 0).subschemeι
      (by simp [J])
    let w : C 0 ⟶ (J 0).subscheme := IsClosedImmersion.lift (J 0).subschemeι (c 0)
      (by simp [J])
    have hu : u ≫ c 0 = (J 0).subschemeι := IsClosedImmersion.lift_fac _ _ _
    have hw : w ≫ (J 0).subschemeι = c 0 := IsClosedImmersion.lift_fac _ _ _
    haveI : IsIso u := ⟨w, by rw [← cancel_mono (J 0).subschemeι, Category.assoc, hw, hu, Category.id_comp],
      by rw [← cancel_mono (c 0), Category.assoc, hu, hw, Category.id_comp]⟩
    have hthick0 := hthick 0
    have hc0 : c 0 ≫ P.hom = (i 0 ≫ (thickObj R I 0 P).hom) ≫ thick R I 0 := by
      simp only [c, pr, Category.assoc]
      rw [pullback.condition]
      rfl
    rw [hf, ← hu, Category.assoc, hc0]
    infer_instance
  obtain ⟨JB, hJB, hsup⟩ := exists_ideal_of_statement I (H R I hI P.left) J Q hQ hJQ hsucc hprop0
  let j := JB.subschemeι
  have hker : ∀ e, j.ker ≤ (c e).ker := fun e => by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    change JB ≤ J e
    rw [← hsup e]
    exact le_sup_left
  let b : ∀ e, C e ⟶ JB.subscheme := fun e => IsClosedImmersion.lift j (c e) (hker e)
  have hb : ∀ e, b e ≫ j = c e := fun e => IsClosedImmersion.lift_fac _ _ _
  refine ⟨JB.subscheme, j, b, inferInstance, hJB, fun e => ?_, fun e => ?_⟩
  · haveI : IsClosedImmersion (b e ≫ j) := by rw [hb]; exact hc e
    refine GlobalTheory.CompanionTheory.GE.PbKer.isPullback_of_ker_eq_sup j (pr e) (b e) (i e) (hb e) ?_
    rw [hb, Scheme.IdealSheafData.ker_subschemeι]
    exact (hsup e).symm
  · rw [← cancel_mono j, Category.assoc, hb, hb]
    change β e ≫ i (e + 1) ≫ pr (e + 1) = i e ≫ pr e
    rw [← Category.assoc, (hβ e).w, Category.assoc, hmapfst]
