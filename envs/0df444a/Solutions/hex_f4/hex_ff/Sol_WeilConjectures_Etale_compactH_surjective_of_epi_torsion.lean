-- Prove2me | solution 1 for WeilConjectures.Etale.compactH_surjective_of_epi_torsion
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T15:56:51.041567+00:00
-- url     : https://prove2.me/submissions/a64d6228-2c2c-45ed-b767-1f29fc156a19

import Mathlib
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs
import Definitions.hex_ba.hex_31.Def_WeilConjectures_TraceFormula_CorollaryNoetherProjMain
import Definitions.hex_24.hex_19.Def_WeilConjectures_Etale_CohColimEtaleHeavy1
import Definitions.hex_16.hex_fa.Def_WeilConjectures_Etale_TorsionColimitGlobalSectionsHeavy2
import Theorems.hex_82.hex_99.Thm_WeilConjectures_Etale_RfShriek_exists_closure_subscheme
import Theorems.hex_a7.hex_86.Thm_WeilConjectures_Etale_RfShriek_isConstructibleTorsion_shriek_of_isConstructible
import Theorems.hex_6c.hex_60.Thm_WeilConjectures_Etale_RfShriek_subsingleton_H_shriek_of_closed
import Theorems.hex_30.hex_e2.Thm_WeilConjectures_Etale_RfShriek_subsingleton_H_shriek_of_ell

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.compactH_surjective_of_epi_torsion`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

universe u

namespace WeilConjectures.Etale.RfShriek

open WeilConjectures.Etale

section Core

open WeilConjectures.TraceFormula

attribute [local instance] MvPolynomial.gradedAlgebra

theorem exists_closedImmersion_PS_of_locallyProjective {K : Type} [Field K] {P : Scheme.{0}}
    (g : P ⟶ Spec (.of K)) (hproj : TraceFormula.Additivity.LocallyProjective K g) :
    ∃ (N : ℕ) (a : P ⟶ Proj.PS K N), IsClosedImmersion a := by
  haveI : Nonempty (Spec (.of K)) := inferInstanceAs (Nonempty (PrimeSpectrum K))
  haveI : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  obtain ⟨A, _, -, -, u, hu, N, jP, hjP, hx, -⟩ := hproj (Classical.arbitrary _)

  have hsurj : Function.Surjective u.base := fun y ↦ by
    obtain ⟨z, -⟩ := hx
    exact ⟨z, Subsingleton.elim _ _⟩
  haveI : IsIso u := (isIso_iff_isOpenImmersion_and_surjective u).mpr ⟨hu, ⟨hsurj⟩⟩
  letI : Algebra K A := (Spec.preimage u).hom.toAlgebra
  have hψ : Spec.map (CommRingCat.ofHom (algebraMap K A)) = u := by
    rw [← Spec.map_preimage u]
    rfl
  have h := ProjSpace.isPullback_map K A N
  haveI : IsIso (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
    rw [hψ]
    infer_instance
  haveI : IsIso (ProjSpace.map K A N) := h.isIso_fst_of_isIso
  haveI := hjP
  exact ⟨N, inv (pullback.snd u g) ≫ jP ≫ ProjSpace.map K A N, inferInstance⟩

end Core

section Absolute

variable {K : Type} [Field K] [IsAlgClosed K] {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  (g : P ⟶ Spec (.of K)) [IsProper g]

theorem hc_vanishing_field_proj_ell (hproj : TraceFormula.Additivity.LocallyProjective K g) (d : ℕ)
    (hd : topologicalKrullDim U ≤ d) (ℓ : ℕ) (hℓ : (ℓ : K) ≠ 0)
    (F : SmallEtaleAbelianSheaf U) (hF : IsConstructibleTorsion F) (hℓF : ℓ • 𝟙 F = 0)
    (r : ℕ) (hr : 2 * d < r) :
    Subsingleton (SmallEtaleCohomology P ((shriek j).obj F) r) := by
  haveI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian g
  haveI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace g
  haveI : IsNoetherian P := {}
  obtain ⟨N, a, ha⟩ := exists_closedImmersion_PS_of_locallyProjective g hproj
  obtain ⟨Z, ι, hι, hsub, hdimZ⟩ := exists_closure_subscheme j g
  haveI := ha
  haveI := hι
  exact subsingleton_H_shriek_of_closed j ι hsub (ι ≫ a) (hdimZ.trans hd) ℓ hℓ F
    (isConstructibleTorsion_shriek_of_isConstructible j hF) hℓF r hr

theorem hc_vanishing_field_proj (hproj : TraceFormula.Additivity.LocallyProjective K g) (d : ℕ)
    (hd : topologicalKrullDim U ≤ d) (ℓ : ℕ) (hℓ : (ℓ : K) ≠ 0)
    (F : SmallEtaleAbelianSheaf U) (hF : IsConstructibleTorsion F)
    (hN : ∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) (r : ℕ) (hr : 2 * d < r) :
    Subsingleton (SmallEtaleCohomology P ((shriek j).obj F) r) := by
  obtain ⟨N, hN⟩ := hN
  exact subsingleton_H_shriek_of_ell j ℓ d
    (fun G hG hℓG r hr ↦ hc_vanishing_field_proj_ell j g hproj d hd ℓ hℓ G hG hℓG r hr)
    N F hF hN r hr

end Absolute

end WeilConjectures.Etale.RfShriek
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

universe u

namespace WeilConjectures.Etale.RfShriek

open WeilConjectures.Etale

variable {U P S : Scheme.{u}}
  (j : U ⟶ P)
  [IsOpenImmersion j]

theorem hc_vanishing_field {K : Type} [Field K] [IsAlgClosed K] {U P : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (g : P ⟶ Spec (.of K)) [IsProper g]
    (hproj : TraceFormula.Additivity.LocallyProjective K g) (d : ℕ) (hd : topologicalKrullDim U ≤ d)
    (ℓ : ℕ) (hℓ : (ℓ : K) ≠ 0) (F : SmallEtaleAbelianSheaf U) (hF : IsConstructibleTorsion F)
    (hN : ∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) (r : ℕ) (hr : 2 * d < r) :
    Subsingleton (SmallEtaleCohomology P ((shriek j).obj F) r) :=

  hc_vanishing_field_proj j g hproj d hd ℓ hℓ F hF hN r hr

end WeilConjectures.Etale.RfShriek
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

/-- Top-degree compactly supported cohomology is right exact on torsion sheaves -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of K)) [IsProper p] (hp : LocallyProjective K p) (d : ℕ)
    [SmoothOfRelativeDimension d (j ≫ p)] {F G : SmallEtaleAbelianSheaf U} (u : F ⟶ G) [Epi u]
    (N : ℕ) (hN : ℓ ^ N • 𝟙 F = 0) :
    Function.Surjective ((compactH j (2 * d)).map u) := by
  have hℓ0 : 0 < ℓ ^ N := pow_pos (Fact.out : ℓ.Prime).pos N
  have hKN : ℓ ^ N • 𝟙 (kernel u) = 0 := by
    apply (cancel_mono (kernel.ι u)).1
    rw [Preadditive.nsmul_comp, Category.id_comp, zero_comp,
      ← Category.comp_id (kernel.ι u), ← Preadditive.comp_nsmul, hN, comp_zero]
  haveI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  haveI : IsLocallyNoetherian U := isLocallyNoetherian_of_isOpenImmersion j
  haveI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace p
  have hdim := WeilConjectures.TraceFormula.NoetherProj.topologicalKrullDim_le_of_smooth (j ≫ p) d
  have toFree : ∀ (F' : SmallEtaleAbelianSheaf P) (n : ℕ), Subsingleton (SmallEtaleCohomology P F' n) →
      Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology P) (topEtale P)) F' n) := by
    intro F' n h
    refine subsingleton_of_forall_eq 0 fun y ↦ ?_
    let e := freeSheafTerminalIso (smallEtaleSiteTopology P) (termIsTerminal P)
    have h1 : (Ext.mk₀ e.inv).comp y (zero_add n) = 0 := @Subsingleton.elim _ h _ _
    have h2 : y = (Ext.mk₀ e.hom).comp ((Ext.mk₀ e.inv).comp y (zero_add n)) (zero_add n) := by
      simp only [Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp]
    rw [h2, h1, Ext.comp_zero]
  have hv0 : Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology P) (topEtale P)) ((shriek j).obj (kernel u))
      (2 * d + 1)) := by
    refine subsingleton_of_forall_eq 0 fun ξ ↦ ?_
    have hT : HenselPair.IsTorsionSheaf (kernel u) := LambdaInj.isTorsionSheaf_of_nsmul_id hℓ0 hKN
    obtain ⟨J, _, _, D, c, ⟨hc⟩, ⟨e⟩, hD⟩ := TorsionColim.exists_isColimit_constructible (kernel u) hT
    let L := shriek j
    have : PreservesColimitsOfSize.{1, 1} L := (shriekAdj j).leftAdjoint_preservesColimits
    have hc' : IsColimit (L.mapCocone c) := isColimitOfPreserves L hc
    obtain ⟨k, x, hx⟩ := (CohColim.extCommutes_topL (2 * d + 1) hc').surj
      (ξ.comp (Ext.mk₀ (L.map e.inv)) (add_zero _))
    have hx' : CohColim.push (L.map (c.ι.app k)) x = ξ.comp (Ext.mk₀ (L.map e.inv)) (add_zero _) := hx
    let ι : D.obj k ⟶ kernel u := c.ι.app k ≫ e.hom
    have hξ : ξ = CohColim.push (L.map ι) x := by
      rw [Functor.map_comp, ← CohColim.push_push, hx', CohColim.push_apply,
        Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Ext.comp_mk₀_id]
    let Dk := D.obj k
    let q := cokernel.π (ℓ ^ N • 𝟙 Dk)
    have hι : (ℓ ^ N • 𝟙 Dk) ≫ ι = 0 := by
      rw [Preadditive.nsmul_comp, Category.id_comp, ← Category.comp_id ι, ← Preadditive.comp_nsmul,
        hKN, comp_zero]
    let ι' : cokernel (ℓ ^ N • 𝟙 Dk) ⟶ kernel u := cokernel.desc _ ι hι
    have hqι : q ≫ ι' = ι := cokernel.π_desc _ _ _
    have hD' : IsConstructibleTorsion (cokernel (ℓ ^ N • 𝟙 Dk)) :=
      isConstructibleTorsion_cokernel _ (hD k) (hD k)
    have hnD' : ℓ ^ N • 𝟙 (cokernel (ℓ ^ N • 𝟙 Dk)) = 0 := by
      rw [← cancel_epi q, comp_zero, Preadditive.comp_nsmul, Category.comp_id,
        ← Category.id_comp q, ← Preadditive.nsmul_comp, cokernel.condition]
    have hz := toFree _ _ (RfShriek.hc_vanishing_field j p hp d hdim ℓ hℓ _ hD' ⟨N, hnD'⟩ (2 * d + 1)
      (Nat.lt_succ_self _))
    rw [hξ, ← hqι, L.map_comp, ← CohColim.push_push, @Subsingleton.elim _ hz (CohColim.push (L.map q) x) 0,
      map_zero]
  have hv : Subsingleton (SmallEtaleCohomology P ((shriek j).obj (kernel u)) (2 * d + 1)) :=
    subsingleton_H_of_ext _ (termIsTerminal P) _ _ hv0
  have hs : (ShortComplex.mk (kernel.ι u) u (kernel.condition u)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel u) }
  haveI := RfShriek.preservesFiniteLimits_shriek j
  have hs' := hs.map_of_exact (shriek j)
  intro z
  change ∃ x, Sheaf.H.map ((shriek j).map u) (2 * d) x = z
  refine Ext.covariant_sequence_exact₃ _ hs' z rfl ?_
  exact @Subsingleton.elim _ hv _ _

end WeilConjectures.Etale
end

end
