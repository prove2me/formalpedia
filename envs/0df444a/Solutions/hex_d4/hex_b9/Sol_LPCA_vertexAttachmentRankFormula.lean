-- Prove2me | solution 1 for LPCA.vertexAttachmentRankFormula
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-15T01:03:52.951925+00:00
-- url     : https://prove2.me/submissions/bc6da995-770e-4ee7-b59e-7736e336f411

import Definitions.hex_8d.hex_87.Def_LPCA_Solutions_LPCA_VertexAttachmentImage_Defs
import Definitions.hex_2b.hex_7f.Def_LPCA_Solutions_LPCA_FamilyHochsterPersistence_MinusOne20261025_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

/-! Helpers copied verbatim (with their certified proofs) from the certified tree:
`LPCA_FamilyHochsterPersistence.lean`, `LPCA_ImagePersistence.lean`,
`LPCA_ComplementLinkIdentities.lean`, `LPCA_FaceLabelNaturality.lean`,
`LPCA_AmbientHochsterRanks.lean`, `LPCA_VertexAttachmentImage.lean`.
None of them is declared in the imported published bundles. -/

namespace LPCA

universe u

section FamilyHochsterPersistence

open CategoryTheory CategoryTheory.Limits

variable (k : Type u) [Field k]

/-- Rank is the dimension of the image of the actual linear map. -/
noncomputable def moduleMapRank {A B : ModuleCat.{u} k} (f : A ⟶ B) : ℕ :=
  Module.finrank k (LinearMap.range f.hom)

theorem moduleMapRank_iso_square {A B X Y : ModuleCat.{u} k}
    (e : A ≅ X) (f : B ≅ Y) (a : A ⟶ B) (b : X ⟶ Y)
    (h : a ≫ f.hom = e.hom ≫ b) : moduleMapRank k a = moduleMapRank k b := by
  have hc : f.hom.hom.comp a.hom = b.hom.comp e.hom.hom :=
    congrArg (fun z => z.hom) h
  have hr : (LinearMap.range a.hom).map f.hom.hom = LinearMap.range b.hom := by
    rw [← LinearMap.range_comp, hc]
    exact LinearMap.range_comp_of_range_eq_top b.hom
      (show LinearMap.range e.hom.hom = ⊤ from LinearEquiv.range e.toLinearEquiv)
  exact (f.toLinearEquiv.finrank_map_eq (LinearMap.range a.hom)).symm.trans
    (congrArg (fun p : Submodule k Y => Module.finrank k p) hr)

end FamilyHochsterPersistence

section ImagePersistence

open CategoryTheory

variable (k : Type u) [Field k]
variable {I : Type*} [Category* I]
variable {F G : I ⥤ ModuleCat.{u} k}

noncomputable def imagePersistenceInclusion (τ : F ⟶ G) : imagePersistence k τ ⟶ G where
  app t := ModuleCat.ofHom (LinearMap.range (τ.app t).hom).subtype
  naturality _s _t _h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

noncomputable def imagePersistenceProjection (τ : F ⟶ G) : F ⟶ imagePersistence k τ where
  app t := ModuleCat.ofHom (τ.app t).hom.rangeRestrict
  naturality s t h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f => f x) (τ.naturality h)

theorem imagePersistenceProjection_surjective (τ : F ⟶ G) (t : I) :
    Function.Surjective ((imagePersistenceProjection k τ).app t) :=
  LinearMap.surjective_rangeRestrict (τ.app t).hom

theorem imagePersistenceInclusion_injective (τ : F ⟶ G) (t : I) :
    Function.Injective ((imagePersistenceInclusion k τ).app t) :=
  Subtype.val_injective

theorem moduleMapRank_comp_surjective {A B C : ModuleCat.{u} k}
    (f : A ⟶ B) (g : B ⟶ C) (hf : Function.Surjective f) :
    moduleMapRank k (f ≫ g) = moduleMapRank k g := by
  change Module.finrank k (LinearMap.range (g.hom.comp f.hom)) =
    Module.finrank k (LinearMap.range g.hom)
  rw [LinearMap.range_comp_of_range_eq_top g.hom
    (LinearMap.range_eq_top_of_surjective f.hom hf)]

theorem moduleMapRank_comp_injective {A B C : ModuleCat.{u} k}
    (f : A ⟶ B) (g : B ⟶ C) (hg : Function.Injective g) :
    moduleMapRank k (f ≫ g) = moduleMapRank k f := by
  change Module.finrank k (LinearMap.range (g.hom.comp f.hom)) =
    Module.finrank k (LinearMap.range f.hom)
  rw [LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective g.hom hg (LinearMap.range f.hom)).finrank_eq.symm

@[reassoc] theorem imagePersistence_composite (τ : F ⟶ G) {s t : I} (h : s ⟶ t) :
    (imagePersistenceProjection k τ).app s ≫ (imagePersistence k τ).map h ≫
        (imagePersistenceInclusion k τ).app t = τ.app s ≫ G.map h := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- The coupled two-time rank is exactly the ordinary rank invariant of
the actual persistent image. This holds before imposing finite dimension. -/
theorem imagePersistence_map_rank (τ : F ⟶ G) {s t : I} (h : s ⟶ t) :
    moduleMapRank k (τ.app s ≫ G.map h) =
      moduleMapRank k ((imagePersistence k τ).map h) := by
  rw [← imagePersistence_composite k τ h]
  exact (moduleMapRank_comp_surjective k ((imagePersistenceProjection k τ).app s)
    ((imagePersistence k τ).map h ≫ (imagePersistenceInclusion k τ).app t)
    (imagePersistenceProjection_surjective k τ s)).trans
      (moduleMapRank_comp_injective k ((imagePersistence k τ).map h)
        ((imagePersistenceInclusion k τ).app t) (imagePersistenceInclusion_injective k τ t))

end ImagePersistence

section ComplementLinkIdentities

open CategoryTheory

variable {V W : Type u} [DecidableEq V] [DecidableEq W]

variable (k : Type u) [Field k] [Fintype V]

/-- Equality of complexes transports the actual restriction map,
including the signs induced by the fixed vertex ordering. -/
theorem reducedFaceCohomologyRestriction_congr (rank : V ↪ ℕ)
    {K K' L L' : Complex V} (h : K.faces ⊆ L.faces)
    (h' : K'.faces ⊆ L'.faces) (hK : K = K') (hL : L = L') (r : ℤ) :
    reducedFaceCohomologyRestriction k rank h r ≫
        (eqToIso (congrArg (fun A => reducedFaceCohomology k rank A r) hK)).hom =
      (eqToIso (congrArg (fun A => reducedFaceCohomology k rank A r) hL)).hom ≫
        reducedFaceCohomologyRestriction k rank h' r := by
  subst K'
  subst L'
  simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp]

end ComplementLinkIdentities

section FaceLabelNaturality

open CategoryTheory HomologicalComplex

variable {V W : Type u} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]

variable (k : Type u) [Field k]

noncomputable def reducedFaceLabelCohomologyIso (rank : V ↪ ℕ)
    (K : Complex V) (e : W ↪ V)
    (hK : ∀ F ∈ K.faces, ∀ v ∈ F, v ∈ Set.range e) (r : ℤ) :
    reducedFaceCohomology k rank K r ≅
      reducedFaceCohomology k (e.trans rank) (restrictComplex K e) r :=
  (homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) r).mapIso
    (offsetFaceLabelComplexIso k rank K e hK (-1))

@[reassoc] theorem reducedFaceLabelCohomologyIso_restriction (rank : V ↪ ℕ)
    {K L : Complex V} (h : K.faces ⊆ L.faces) (e : W ↪ V)
    (hK : ∀ F ∈ K.faces, ∀ v ∈ F, v ∈ Set.range e)
    (hL : ∀ F ∈ L.faces, ∀ v ∈ F, v ∈ Set.range e) (r : ℤ) :
    reducedFaceCohomologyRestriction k rank h r ≫
        (reducedFaceLabelCohomologyIso k rank K e hK r).hom =
      (reducedFaceLabelCohomologyIso k rank L e hL r).hom ≫
        reducedFaceCohomologyRestriction k (e.trans rank) (restrictComplex_faces_mono h e) r := by
  change homologyMap (offsetFaceRestriction k rank h (-1)) r ≫
      homologyMap (offsetFaceLabelComplexIso k rank K e hK (-1)).hom r =
    homologyMap (offsetFaceLabelComplexIso k rank L e hL (-1)).hom r ≫ _
  rw [← homologyMap_comp, offsetFaceLabelComplexIso_restriction k rank h e hK hL (-1),
    homologyMap_comp]
  rfl

end FaceLabelNaturality

section AmbientHochsterRanks

open CategoryTheory

variable {V W : Type u} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]
variable (k : Type u) [Field k]

theorem reducedFaceMapRank_congr (rank : V ↪ ℕ)
    {K K' L L' : Complex V} (h : K.faces ⊆ L.faces) (h' : K'.faces ⊆ L'.faces)
    (hK : K = K') (hL : L = L') (r : ℤ) :
    moduleMapRank k (reducedFaceCohomologyRestriction k rank h r) =
      moduleMapRank k (reducedFaceCohomologyRestriction k rank h' r) :=
  moduleMapRank_iso_square k
    (eqToIso (congrArg (fun A => reducedFaceCohomology k rank A r) hL))
    (eqToIso (congrArg (fun A => reducedFaceCohomology k rank A r) hK)) _ _
    (reducedFaceCohomologyRestriction_congr k rank h h' hK hL r)

theorem reducedFaceMapRank_labels (rank : V ↪ ℕ)
    {K L : Complex V} (h : K.faces ⊆ L.faces) (e : W ↪ V)
    (hK : ∀ F ∈ K.faces, ∀ v ∈ F, v ∈ Set.range e)
    (hL : ∀ F ∈ L.faces, ∀ v ∈ F, v ∈ Set.range e) (r : ℤ) :
    moduleMapRank k (reducedFaceCohomologyRestriction k rank h r) =
      moduleMapRank k (reducedFaceCohomologyRestriction k (e.trans rank)
        (restrictComplex_faces_mono h e) r) :=
  moduleMapRank_iso_square k
    (reducedFaceLabelCohomologyIso k rank L e hL r)
    (reducedFaceLabelCohomologyIso k rank K e hK r) _ _
    (reducedFaceLabelCohomologyIso_restriction k rank h e hK hL r)

end AmbientHochsterRanks

section VertexAttachmentImage

open CategoryTheory

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

/-- The paper's coupled two-time rank, before specializing to the
squarefree representative b=-1_sigma. Its arrows run from t to s. -/
noncomputable def vertexAttachmentRank (rank : V ↪ ℕ)
    (K : Complex V) (f : Finset V → ℝ) (hf : FiltrationMonotone K f)
    (i : V) (b : {v : V // v ≠ i} → ℤ) (q : ℕ) (s t : ℝ) (hst : s ≤ t) : ℕ :=
  moduleMapRank k
    ((vertexAttachmentPieceTransformation k rank K f hf i b q).app (OrderDual.toDual t) ≫
      (vertexLinkPiecePersistence k rank K f hf i b q).map
        (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst)))

theorem vertexAttachmentRank_naturality (rank : V ↪ ℕ)
    (K : Complex V) (f : Finset V → ℝ) (hf : FiltrationMonotone K f)
    (i : V) (b : {v : V // v ≠ i} → ℤ) (q : ℕ) (s t : ℝ) (hst : s ≤ t) :
    vertexAttachmentRank k rank K f hf i b q s t hst =
      moduleMapRank k
        ((vertexDeletionPiecePersistence k rank K f hf i b q).map
            (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst)) ≫
          (vertexAttachmentPieceTransformation k rank K f hf i b q).app (OrderDual.toDual s)) := by
  exact congrArg (moduleMapRank k)
    ((vertexAttachmentPieceTransformation k rank K f hf i b q).naturality
      (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst))).symm

/-- Corollary 4.2's image-rank assertion, with the actual Ext attachment
arrow and actual restricted link maps. -/
theorem vertexAttachmentRank_image (rank : V ↪ ℕ)
    (K : Complex V) (f : Finset V → ℝ) (hf : FiltrationMonotone K f)
    (i : V) (b : {v : V // v ≠ i} → ℤ) (q : ℕ) (s t : ℝ) (hst : s ≤ t) :
    vertexAttachmentRank k rank K f hf i b q s t hst =
      moduleMapRank k ((vertexAttachmentImagePersistence k rank K f hf i b q).map
        (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst))) :=
  imagePersistence_map_rank k (vertexAttachmentPieceTransformation k rank K f hf i b q)
    (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst))

theorem attachmentCrossComplementInclusion
    (K : Complex V) (f : Finset V → ℝ) (hf : FiltrationMonotone K f)
    (i : V) (s t : ℝ) (hst : s ≤ t) :
    (linkComplementFamily K f hf i s).faces ⊆
      (deletionComplementFamily K f hf i t).faces :=
  Finset.Subset.trans (linkComplementFamily_mono K f hf i hst)
    (linkComplement_faces_subset_deletion (level K f hf t) i)

/-- The coupled rank is a single ordinary reduced-cohomology restriction
from the deletion link at t to the link link at s. -/
theorem vertexAttachmentRank_cohomology_complement (rank : V ↪ ℕ)
    (K : Complex V) (f : Finset V → ℝ) (hf : FiltrationMonotone K f)
    (i : V) (b : {v : V // v ≠ i} → ℤ) (q : ℕ) (s t : ℝ) (hst : s ≤ t)
    (hb : positiveSupport b = ∅) :
    vertexAttachmentRank k rank K f hf i b q s t hst =
      moduleMapRank k (reducedFaceCohomologyRestriction k ((complementEmbedding i).trans rank)
        (link_faces_mono (attachmentCrossComplementInclusion K f hf i s t hst)
          (negativeSupport b)) ((q : ℤ) - ((negativeSupport b).card : ℤ) - 1)) := by
  change moduleMapRank k
    (supportCohomologyPieceRestriction k ((complementEmbedding i).trans rank)
        (linkComplement_faces_subset_deletion (level K f hf t) i) Finset.univ b q ≫
      supportCohomologyPieceRestriction k ((complementEmbedding i).trans rank)
        (linkComplementFamily_mono K f hf i hst) Finset.univ b q) = _
  rw [supportCohomologyPieceRestriction_comp]
  exact moduleMapRank_iso_square k
    (canonicalHochsterSupportPieceIso k ((complementEmbedding i).trans rank)
      (deletionComplementFamily K f hf i t) b q hb)
    (canonicalHochsterSupportPieceIso k ((complementEmbedding i).trans rank)
      (linkComplementFamily K f hf i s) b q hb) _ _
    (canonicalHochsterSupportPieceIso_restriction k ((complementEmbedding i).trans rank)
      (attachmentCrossComplementInclusion K f hf i s t hst) b q hb)

/-- Corollary 4.2 in the original ambient face labels, including void
levels and reduced degree -1. Deleting i from the link is the paper's A;
the link of sigma union {i} is its B. -/
theorem vertexAttachmentRank_cohomology_ambient (rank : V ↪ ℕ)
    (K : Complex V) (f : Finset V → ℝ) (hf : FiltrationMonotone K f)
    (i : V) (b : {v : V // v ≠ i} → ℤ) (q : ℕ) (s t : ℝ) (hst : s ≤ t)
    (hb : positiveSupport b = ∅) :
    vertexAttachmentRank k rank K f hf i b q s t hst =
      moduleMapRank k (reducedFaceCohomologyRestriction k rank
        (attachmentCrossAmbientInclusion K f hf i (negativeSupport b) s t hst)
        ((q : ℤ) - ((negativeSupport b).card : ℤ) - 1)) := by
  let σ := negativeSupport b
  let e := complementEmbedding i
  let r := (q : ℤ) - (σ.card : ℤ) - 1
  let hA := attachmentCrossAmbientInclusion K f hf i σ s t hst
  calc
    _ = moduleMapRank k (reducedFaceCohomologyRestriction k (e.trans rank)
        (link_faces_mono (attachmentCrossComplementInclusion K f hf i s t hst) σ) r) :=
      vertexAttachmentRank_cohomology_complement k rank K f hf i b q s t hst hb
    _ = moduleMapRank k (reducedFaceCohomologyRestriction k (e.trans rank)
        (restrictComplex_faces_mono hA e) r) :=
      reducedFaceMapRank_congr k (e.trans rank) _ _
        (link_link_complement (level K f hf s) i σ)
        (link_deletion_complement (level K f hf t) i σ) r
    _ = _ := (reducedFaceMapRank_labels k rank hA e
      (link_union_singleton_faces_in_complement _ i (σ.map e))
      (deletion_faces_in_complement _ i) r).symm

end VertexAttachmentImage

end LPCA

open LPCA

open CategoryTheory

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

theorem solution
    (rank : V ↪ ℕ)
    (K : Complex V) (f : Finset V → ℝ) (hf : FiltrationMonotone K f)
    (i : V) (q : ℕ) (σ : Finset {v : V // v ≠ i})
    (hσ : σ.map (complementEmbedding i) ∈ (link K {i}).faces)
    (s t : ℝ) (hst : s ≤ t) :
    Module.finrank k (LinearMap.range
        ((vertexAttachmentPieceTransformation k rank K f hf i (squarefreeNegativeDegree σ) q).app
            (OrderDual.toDual t) ≫
          (vertexLinkPiecePersistence k rank K f hf i (squarefreeNegativeDegree σ) q).map
            (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst))).hom) =
      Module.finrank k (LinearMap.range
        ((vertexDeletionPiecePersistence k rank K f hf i (squarefreeNegativeDegree σ) q).map
            (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst)) ≫
          (vertexAttachmentPieceTransformation k rank K f hf i (squarefreeNegativeDegree σ) q).app
            (OrderDual.toDual s)).hom) ∧
    Module.finrank k (LinearMap.range
        ((vertexAttachmentPieceTransformation k rank K f hf i (squarefreeNegativeDegree σ) q).app
            (OrderDual.toDual t) ≫
          (vertexLinkPiecePersistence k rank K f hf i (squarefreeNegativeDegree σ) q).map
            (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst))).hom) =
      Module.finrank k (LinearMap.range
        (reducedFaceCohomologyRestriction k rank
          (attachmentCrossAmbientInclusion K f hf i σ s t hst)
          ((q : ℤ) - (σ.card : ℤ) - 1)).hom) ∧
    Module.finrank k (LinearMap.range
        ((vertexAttachmentPieceTransformation k rank K f hf i (squarefreeNegativeDegree σ) q).app
            (OrderDual.toDual t) ≫
          (vertexLinkPiecePersistence k rank K f hf i (squarefreeNegativeDegree σ) q).map
            (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst))).hom) =
      Module.finrank k (LinearMap.range
        ((vertexAttachmentImagePersistence k rank K f hf i (squarefreeNegativeDegree σ) q).map
          (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst))).hom) := by
  have hpos : positiveSupport (squarefreeNegativeDegree σ) = ∅ :=
    positiveSupport_squarefreeNegativeDegree σ
  have hamb := vertexAttachmentRank_cohomology_ambient k rank K f hf i
    (squarefreeNegativeDegree σ) q s t hst hpos
  have hrel : ∀ τ : Finset {v : V // v ≠ i}, τ = σ →
      moduleMapRank k (reducedFaceCohomologyRestriction k rank
          (attachmentCrossAmbientInclusion K f hf i τ s t hst)
          ((q : ℤ) - (τ.card : ℤ) - 1)) =
        Module.finrank k (LinearMap.range
          (reducedFaceCohomologyRestriction k rank
            (attachmentCrossAmbientInclusion K f hf i σ s t hst)
            ((q : ℤ) - (σ.card : ℤ) - 1)).hom) := by
    rintro τ rfl
    rfl
  exact ⟨vertexAttachmentRank_naturality k rank K f hf i (squarefreeNegativeDegree σ) q s t hst,
    hamb.trans (hrel _ (negativeSupport_squarefreeNegativeDegree σ)),
    vertexAttachmentRank_image k rank K f hf i (squarefreeNegativeDegree σ) q s t hst⟩
