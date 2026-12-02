-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.exists_safe_fold_after_unfold
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:30:54.037512+00:00
-- url     : https://prove2.me/submissions/fc509553-c43d-40da-a413-b43f072cb002

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
import Theorems.hex_ec.hex_f5.Thm_MarshallHall_GeneralGrushko_unfold_duplicate_safe_tail
import Theorems.hex_6a.hex_d4.Thm_MarshallHall_GeneralGrushko_unfoldedMarkedGraphNew_isGenerating
import Theorems.hex_b6.hex_66.Thm_MarshallHall_GeneralGrushko_unfoldedMarkedGraphNew_weaklyConnected
import Theorems.hex_a7.hex_28.Thm_MarshallHall_GeneralGrushko_unfoldNew_ne_vertexAt_of_ne_source
import Theorems.hex_af.hex_7c.Thm_MarshallHall_GeneralGrushko_exists_safe_folded_marked_graph
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl



set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type v} [Group G] [Group H]
  {V : Type u} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = M.base)
    {b : Symmetrify V}
    (q : @Quiver.Path (Symmetrify V)
      (@Quiver.symmetrifyQuiver V _) (show V from allArrowTarget e₀)
      b)
    (hb : (show V from b) ≠ allArrowSource e₀)
    (hq : M.labeling.symmIsMonochromatic q
      (unfoldEdgeColor M.labeling e₀))
    (hread : M.labeling.symmPathRead q =
      (separatedMap (allArrowLabel M.labeling e₀))⁻¹)
    (hgen : M.IsGenerating) (hconn : M.WeaklyConnected) :
    letI : Fintype (UnfoldVertex (allArrowSource e₀)) :=
      unfoldVertexFintype (allArrowSource e₀)
    letI : Quiver (UnfoldVertex (allArrowSource e₀)) :=
      unfoldQuiver M.labeling e₀
    letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
      unfoldHasReverse M.labeling e₀
    letI (x y : UnfoldVertex (allArrowSource e₀)) : Fintype (x ⟶ y) :=
      unfoldQuiverHomFintype M.labeling e₀ x y
    ∃ e₁ : AllArrow,
      ∃ ha₁ : allArrowSource e₁ = unfoldNew (allArrowSource e₀),
        ∃ q₁ : @Quiver.Path
          (Symmetrify (UnfoldVertex (allArrowSource e₀)))
          (@Quiver.symmetrifyQuiver (UnfoldVertex (allArrowSource e₀))
            (unfoldQuiver M.labeling e₀))
          ((@Quiver.Symmetrify.of (UnfoldVertex (allArrowSource e₀))
            (unfoldQuiver M.labeling e₀)).obj (allArrowTarget e₁))
          ((@Quiver.Symmetrify.of (UnfoldVertex (allArrowSource e₀))
            (unfoldQuiver M.labeling e₀)).obj
            (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
              (show V from b) (unfoldEdgeColor M.labeling e₀))),
          ∃ hq₁ : foldSymmPathAvoid (qV := unfoldQuiver M.labeling e₀)
              e₁ q₁,
            @MarkedBinaryGraph.IsGenerating n G H
                (foldVertex (unfoldNew (allArrowSource e₀))
                  (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
                    (show V from b) (unfoldEdgeColor M.labeling e₀)))
                _ _ (foldQuiver e₁) (foldHasReverse e₁)
                (foldedMarkedGraphSymm
                  (unfoldedMarkedGraphNew M e₀ ha) e₁ ha₁ q₁ hq₁) ∧
            @MarkedBinaryGraph.WeaklyConnected n G H
                (foldVertex (unfoldNew (allArrowSource e₀))
                  (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
                    (show V from b) (unfoldEdgeColor M.labeling e₀)))
                _ _ (foldQuiver e₁) (foldHasReverse e₁)
                (foldedMarkedGraphSymm
                  (unfoldedMarkedGraphNew M e₀ ha) e₁ ha₁ q₁ hq₁) ∧
            Fintype.card (foldVertex (unfoldNew (allArrowSource e₀))
              (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
                (show V from b) (unfoldEdgeColor M.labeling e₀))) <
              Fintype.card (UnfoldVertex (allArrowSource e₀)) := by
  letI : Fintype (UnfoldVertex (allArrowSource e₀)) :=
    unfoldVertexFintype (allArrowSource e₀)
  letI : Quiver (UnfoldVertex (allArrowSource e₀)) :=
    unfoldQuiver M.labeling e₀
  letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
    unfoldHasReverse M.labeling e₀
  letI (x y : UnfoldVertex (allArrowSource e₀)) : Fintype (x ⟶ y) :=
    unfoldQuiverHomFintype M.labeling e₀ x y
  let b₁ : UnfoldVertex (allArrowSource e₀) :=
    unfoldVertexAt M.labeling (allArrowSource e₀) e₀
      (show V from b) (unfoldEdgeColor M.labeling e₀)
  let p₀ := unfoldDuplicateFoldPath M.labeling e₀ q hq
  let hp : @Quiver.Path (Symmetrify (UnfoldVertex (allArrowSource e₀)))
      (@Quiver.symmetrifyQuiver (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver M.labeling e₀))
      (unfoldNew (allArrowSource e₀))
      ((@Quiver.Symmetrify.of (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver M.labeling e₀)).obj b₁) := by
    exact p₀
  have hpread :
      (unfoldLabelling M.labeling e₀).symmPathRead hp = 1 := by
    dsimp [hp, p₀, b₁]
    exact (unfold_duplicate_safe_tail M.labeling e₀ q hq hread).2
  have hdecomp : ∃ c : Symmetrify (UnfoldVertex (allArrowSource e₀)),
      ∃ e : @Quiver.Hom (Symmetrify (UnfoldVertex (allArrowSource e₀)))
        (@Quiver.symmetrifyQuiver (UnfoldVertex (allArrowSource e₀))
          (unfoldQuiver M.labeling e₀))
        (show Symmetrify (UnfoldVertex (allArrowSource e₀)) from
          unfoldNew (allArrowSource e₀)) c,
      ∃ q₁ : @Quiver.Path
        (Symmetrify (UnfoldVertex (allArrowSource e₀)))
        (@Quiver.symmetrifyQuiver (UnfoldVertex (allArrowSource e₀))
          (unfoldQuiver M.labeling e₀)) c
        (show Symmetrify (UnfoldVertex (allArrowSource e₀)) from b₁),
        hp = e.toPath.comp q₁ ∧ foldSymmPathAvoid (symmOrientedArrow e) q₁ := by
    let eD : @Quiver.Hom
        (Symmetrify (UnfoldVertex (allArrowSource e₀)))
        (@Quiver.symmetrifyQuiver (UnfoldVertex (allArrowSource e₀))
          (unfoldQuiver M.labeling e₀))
        (unfoldNew (allArrowSource e₀))
        (unfoldVertexAt M.labeling (allArrowSource e₀) e₀
          (allArrowTarget e₀) (unfoldEdgeColor M.labeling e₀)) :=
      Sum.inl (unfoldDuplicateForward M.labeling e₀)
    let q₁ := (@Quiver.Symmetrify.of (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver M.labeling e₀)).mapPath
      (unfoldSymmMonochromaticPath M.labeling e₀
        (unfoldEdgeColor M.labeling e₀) q hq)
    refine ⟨_, eD, q₁, ?_, ?_⟩
    · change unfoldDuplicateFoldPath M.labeling e₀ q hq =
        eD.toPath.comp q₁
      rfl
    · exact (unfold_duplicate_safe_tail M.labeling e₀ q hq hread).1
  have hgen' :
      (@MarkedBinaryGraph.IsGenerating n G H
        (UnfoldVertex (allArrowSource e₀)) _ _
        (unfoldQuiver M.labeling e₀) (unfoldHasReverse M.labeling e₀)
        (unfoldedMarkedGraphNew M e₀ ha)) :=
    unfoldedMarkedGraphNew_isGenerating M e₀ ha hgen
  have hconn' :
      (@MarkedBinaryGraph.WeaklyConnected n G H
        (UnfoldVertex (allArrowSource e₀)) _ _
        (unfoldQuiver M.labeling e₀) (unfoldHasReverse M.labeling e₀)
        (unfoldedMarkedGraphNew M e₀ ha)) :=
    unfoldedMarkedGraphNew_weaklyConnected M e₀ ha hconn
  obtain ⟨e₁, ha₁, q₁, hq₁, hgen₁, hconn₁, hcard₁⟩ :=
    exists_safe_folded_marked_graph
      (M := unfoldedMarkedGraphNew M e₀ ha)
      (a := unfoldNew (allArrowSource e₀)) (b := b₁)
      (unfoldNew_ne_vertexAt_of_ne_source M.labeling e₀ hb) hp hpread hdecomp
      hgen' hconn'
  exact ⟨e₁, ha₁, q₁, hq₁, hgen₁, hconn₁, hcard₁⟩
end MarshallHall.GeneralGrushko
