-- Prove2me | solution 1 for GlobalTheory.ProperCurve.exists_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:29:51.136504+00:00
-- url     : https://prove2.me/submissions/f4b8c1dd-c23e-4b2d-885a-92f69e1ee498

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_13.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsLineBundleExtension
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalSubringGenericPoint
import Theorems.hex_a1.hex_db.Thm_GlobalTheory_ProperCurve_mem_localSubring_genericPoint
import Theorems.hex_40.hex_f0.Thm_GlobalTheory_ExtendLineBundle_eventually_mem
import Theorems.hex_b5.hex_58.Thm_GlobalTheory_ExtendLineBundle_exists_section
import Theorems.hex_cf.hex_e8.Thm_GlobalTheory_ExtendLineBundle_inv_germ_mem
import Theorems.hex_e1.hex_7b.Thm_GlobalTheory_ProjSpace_IsCoordFamily_toHom_preimage
import Theorems.hex_0e.hex_e9.Thm_GlobalTheory_ProjSpace_IsCoordFamily_toHom_str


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Polynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ProperCurve
open GlobalTheory.ExtendLineBundle GlobalTheory.ProjSpace
variable {C : Scheme.{0}} [IsIntegral C]
attribute [local instance] GlobalTheory.ProperCurve.specOrder
namespace GlobalTheory.ProperCurve
theorem _root_.solution {k : Type} [Field k] (f : C ⟶ Sp k) {n : ℕ} (t : Fin (n + 1) → C.functionField)
    (ht : ∀ i, t i ≠ 0) (H : ∀ x, ∃ i, ∀ j, t j / t i ∈ localSubring x) :
    ∃ φ : C ⟶ PSpace k n, φ ≫ PSpace.str k n = f ∧
      ∀ i x, φ x ∈ chart k n i ↔ ∀ j, t j / t i ∈ localSubring x := by
  let U : Fin (n + 1) → C.Opens := fun i => ⟨{x | ∀ j, t j / t i ∈ localSubring x},
    isOpen_iff_mem_nhds.2 fun x hx => Filter.eventually_all.2 fun j => eventually_mem (hx j)⟩
  have hη : ∀ i, genericPoint C ∈ U i := fun i j => mem_localSubring_genericPoint _
  choose r hr using fun i j => exists_section (hη i) (t := t j / t i) fun x hx => hx j
  have hF : IsCoordFamily U r := by
    refine ⟨top_le_iff.1 fun x _ => Opens.mem_iSup.2 (H x), fun i => ?_, fun i j l => ?_,
      fun i j x hx l => ?_⟩
    · refine germ_injective_of_isIntegral C _ (hη i) ?_
      rw [hr, map_one, div_self (ht i)]
    · refine germ_injective_of_isIntegral C (U := U i ⊓ U j) _ ⟨hη i, hη j⟩ ?_
      have e : ∀ (V : C.Opens) (h : U i ⊓ U j ≤ V) (s : Γ(C, V)),
          C.presheaf.germ (U i ⊓ U j) _ ⟨hη i, hη j⟩ (resG C h s) =
            C.presheaf.germ V _ (h ⟨hη i, hη j⟩) s := fun V h s =>
        C.presheaf.germ_res_apply (homOfLE h) _ _ _
      rw [map_mul, e, e, e, hr, hr, hr]
      change (t j / t i) * (t l / t j) = t l / t i
      field_simp [ht i, ht j]
    · have h1 := (inv_germ_mem _ (hη i) hx).2
      rw [hr] at h1
      have h2 := mul_mem (C.basicOpen_le _ hx l) h1
      convert h2 using 1
      field_simp [ht i, ht j]
  exact ⟨hF.toHom f, hF.toHom_str f, fun i x => SetLike.ext_iff.1 (hF.toHom_preimage f i) x⟩
end GlobalTheory.ProperCurve
