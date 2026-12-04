-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartBijOf.rel_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:13:31.881901+00:00
-- url     : https://prove2.me/submissions/254fd4d0-8ad9-428f-bba5-96e485d6c106

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_d4.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterEqBasicOpen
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
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartBijOf
open CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT
namespace GlobalTheory.CompanionTheory.ChartBijOf
theorem _root_.solution (hR : AffRel) (K : Type) [Field K] [CharZero K] (W Z : Scheme.{0}) (q : Z ⟶ Spec (CommRingCat.of K)) (i : W ⟶ Z)
    [IsClosedImmersion i] (hQ : Cosieve (On q i)) (V : Z.Opens) (d d' : ℕ) (c : Nonempty (Coord q V d))
    (c' : Nonempty (Coord (i ≫ q) (i ⁻¹ᵁ V) d')) (a : ℕ) (e : Om K (Sec q V) a →ₗ[K] HV q V a a) (he : IsOm q V a e)
    (hb : Function.Bijective e) :
    (∀ j, j ≠ a → Subsingleton ((RC (G q a) (inU q V) hQ).H j)) ∧ Function.Injective ((incl (G q a) (inU q V) hQ).mapH a) ∧
    ∃ E : relOm K (show Ideal (Sec q V) from RingHom.ker (i.app V).hom) a ≃ₗ[K] (RC (G q a) (inU q V) hQ).H a,
      ∀ ω, (incl (G q a) (inU q V) hQ).mapH a (E ω) = e ω := by
  obtain ⟨hsub, hall⟩ := hR K W Z q i hQ V d d' c c' a
  obtain ⟨hinj, hrange⟩ := hall e he (incl (G q a) (inU q V) hQ) (fun n x => rfl)
  refine ⟨hsub, hinj, ?_⟩
  let eE : Om K (Sec q V) a ≃ₗ[K] HV q V a a := LinearEquiv.ofBijective e hb
  let ι := (incl (G q a) (inU q V) hQ).mapH a
  have hmem : ∀ x, eE.symm (ι x) ∈ relOm K (show Ideal (Sec q V) from RingHom.ker (i.app V).hom) a :=
    fun x => (hrange (eE.symm (ι x))).1 ⟨x, (eE.apply_symm_apply (ι x)).symm⟩
  let F : (RC (G q a) (inU q V) hQ).H a →ₗ[K]
      relOm K (show Ideal (Sec q V) from RingHom.ker (i.app V).hom) a :=
    LinearMap.codRestrict
      ((relOm K (show Ideal (Sec q V) from RingHom.ker (i.app V).hom) a).restrictScalars K)
      (eE.symm.toLinearMap ∘ₗ ι) hmem
  have hF : ∀ x, ((F x : relOm K (show Ideal (Sec q V) from RingHom.ker (i.app V).hom) a) :
      Om K (Sec q V) a) = eE.symm (ι x) := fun x => rfl
  have hFinj : Function.Injective F := by
    intro x y hxy
    have h1 : eE.symm (ι x) = eE.symm (ι y) := by rw [← hF, ← hF, hxy]
    exact hinj (eE.symm.injective h1)
  have hFsurj : Function.Surjective F := by
    intro ω
    obtain ⟨x, hx⟩ := (hrange ω.1).2 ω.2
    refine ⟨x, Subtype.ext ?_⟩
    rw [hF, hx]
    exact eE.symm_apply_apply ω.1
  refine ⟨(LinearEquiv.ofBijective F ⟨hFinj, hFsurj⟩).symm, fun ω => ?_⟩
  have h1 := (LinearEquiv.ofBijective F ⟨hFinj, hFsurj⟩).apply_symm_apply ω
  have h2 : eE.symm (ι ((LinearEquiv.ofBijective F ⟨hFinj, hFsurj⟩).symm ω)) = ω := by
    rw [← hF]
    exact congrArg Subtype.val h1
  exact (eE.apply_symm_apply _).symm.trans (congrArg eE h2)
end GlobalTheory.CompanionTheory.ChartBijOf
