-- Prove2me | solution 1 for DifferentiableLines.FlagIso.exists_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:45:39.285297+00:00
-- url     : https://prove2.me/submissions/3411881a-b62d-4108-be88-f804be38a272

import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MulLeftCompOfPullbackPointEquivMul
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_bb.hex_83.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_IsIsoOfIntegral
import Theorems.hex_fc.hex_ee.Thm_DifferentiableLines_FlagIso_hom_ext_local
import Theorems.hex_61.hex_eb.Thm_DifferentiableLines_FlagIso_exists_fac
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open DifferentiableLines DifferentiableLines.FlagIso
namespace DifferentiableLines.FlagIso
theorem _root_.solution {X Z : Scheme.{0}}
    (R : ∀ (S : Type) [CommRing S] [IsLocalRing S], (Sp S ⟶ X) → (Sp S ⟶ Z) → Prop)
    (uniq : ∀ (S : Type) [CommRing S] [IsLocalRing S] t z z', R S t z → R S t z' → z = z')
    (loc : ∀ x : X, ∃ (U : Scheme.{0}) (j : U ⟶ X) (_ : IsOpenImmersion j) (a : U ⟶ Z), x ∈ Set.range j ∧
      ∀ (S : Type) [CommRing S] [IsLocalRing S] (t : Sp S ⟶ U), R S (t ≫ j) (t ≫ a)) :
    ∃ h : X ⟶ Z, ∀ (S : Type) [CommRing S] [IsLocalRing S] (t : Sp S ⟶ X), R S t (t ≫ h) := by
  choose U j hj a hx hR using loc
  let 𝒰 : X.OpenCover := Scheme.Cover.mkOfCovers X U j (fun x => ⟨x, hx x⟩) hj
  have hc : ∀ x y : X, pullback.fst (j x) (j y) ≫ a x = pullback.snd _ _ ≫ a y := fun x y =>
    hom_ext_local fun S _ _ t => by
      have h1 := hR x S (t ≫ pullback.fst (j x) (j y))
      have h2 := hR y S (t ≫ pullback.snd (j x) (j y))
      have e : (t ≫ pullback.snd (j x) (j y)) ≫ j y = (t ≫ pullback.fst (j x) (j y)) ≫ j x := by
        rw [Category.assoc, Category.assoc]
        exact congrArg (t ≫ ·) (pullback.condition (f := j x) (g := j y)).symm
      rw [e] at h2
      rw [← Category.assoc, ← Category.assoc]
      exact uniq S _ _ _ h1 h2
  refine ⟨𝒰.glueMorphisms a hc, fun S _ _ t => ?_⟩
  obtain ⟨x, t', rfl⟩ : ∃ (x : X) (t' : Sp S ⟶ U x), t' ≫ j x = t :=
    ⟨_, exists_fac (j (t (IsLocalRing.closedPoint S))) t (hx _)⟩
  have e : j x ≫ 𝒰.glueMorphisms a hc = a x := 𝒰.ι_glueMorphisms a hc x
  rw [Category.assoc t' (j x) (𝒰.glueMorphisms a hc), e]
  exact hR x S t'
end DifferentiableLines.FlagIso
