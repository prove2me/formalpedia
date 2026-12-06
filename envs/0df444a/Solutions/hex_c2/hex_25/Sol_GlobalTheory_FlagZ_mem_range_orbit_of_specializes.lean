-- Prove2me | solution 1 for GlobalTheory.FlagZ.mem_range_orbit_of_specializes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:48:00.551815+00:00
-- url     : https://prove2.me/submissions/3c3dcb74-41b7-4728-ac02-759949c996a7

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_05.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfValILeOne
import Definitions.hex_49.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOrbitMapSurjective
import Theorems.hex_e6.hex_33.Thm_GlobalTheory_FlagZ_exists_eq_flagPt_of_valuationRing
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open IsLocalRing
open GlobalTheory GlobalTheory.FlagZ
variable {ι κ : Type} [Fintype ι] [Finite κ] {N : ℕ} (a : κ → ι) (l : κ → Fin (N + 1))
namespace GlobalTheory.FlagZ
theorem _root_.solution (x' : Sp (GLRing ι N)) (y : Part a l) (h : orbit a l x' ⤳ y) :
    y ∈ Set.range (orbit a l) := by
  let φ : (Part a l).presheaf.stalk y ⟶ (Sp (GLRing ι N)).residueField x' :=
    (Part a l).presheaf.stalkSpecializes h ≫ (orbit a l).stalkMap x' ≫ (Sp (GLRing ι N)).residue x'
  obtain ⟨A, hA, hA_local⟩ := exists_factor_valuationRing φ.hom
  let χ : (Part a l).presheaf.stalk y ⟶ .of A := CommRingCat.ofHom (φ.hom.codRestrict _ hA)
  have w : (Sp (GLRing ι N)).fromSpecResidueField x' ≫ orbit a l =
      Spec.map (CommRingCat.ofHom (algebraMap A ((Sp (GLRing ι N)).residueField x'))) ≫
        Spec.map χ ≫ (Part a l).fromSpecStalk y := by
    rw [Scheme.fromSpecResidueField, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk h]
    simp_rw [← Spec.map_comp_assoc]
    rfl
  obtain ⟨k, hk⟩ := exists_eq_flagPt_of_valuationRing a l A ((Sp (GLRing ι N)).residueField x') _ _ w
  refine ⟨spMap (evalGL k) (closedPoint A), ?_⟩
  have h₁ : Spec.map χ (closedPoint A) = closedPoint ((Part a l).presheaf.stalk y) :=
    comap_closedPoint (S := A) (φ.hom.codRestrict A.toSubring hA)
  have h₂ : (Spec.map χ ≫ (Part a l).fromSpecStalk y) (closedPoint A) = y :=
    (Scheme.Hom.comp_apply _ _ _).trans
      ((congrArg ((Part a l).fromSpecStalk y) h₁).trans (Part a l).fromSpecStalk_closedPoint)
  rw [hk] at h₂
  exact (Scheme.Hom.comp_apply _ _ _).symm.trans h₂
end GlobalTheory.FlagZ
