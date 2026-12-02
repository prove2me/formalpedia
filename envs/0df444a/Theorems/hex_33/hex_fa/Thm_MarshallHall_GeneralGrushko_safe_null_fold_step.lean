-- Prove2me | Theorems.hex_33.hex_fa.Thm_MarshallHall_GeneralGrushko_safe_null_fold_step
-- name    : MarshallHall.GeneralGrushko.safe_null_fold_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:27:09.311392+00:00
-- url     : https://prove2.me/theorems/33fac785-8525-5fed-9c2c-8d3ce4e68c1a
-- title:
--   General Grushko: safe null fold step
-- statement:
--   The General Grushko construction uses the safe null fold step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReductionChain.lean#L98-L156
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReductionChain.lean#L98-L156

import Definitions.hex_6c.hex_b0.Def_MarshallHall_GrushkoInvariant
import Definitions.hex_28.hex_db.Def_MarshallHall_GrushkoReductionChain
set_option autoImplicit true
set_option maxHeartbeats 1000000
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.safe_null_fold_step {n : ℕ}
    {V : Type v} [Fintype V] [qV : Quiver V]
    [hV : HasInvolutiveReverse V]
    [hHom : ∀ a b : V, Fintype (a ⟶ b)]
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    (hfree : ReverseFree (V := V)) (hgen : M.IsGenerating)
    (hconn : M.WeaklyConnected)
    (hEuler : Fintype.card (AllArrow (V := V)) ≤
      2 * (n + Fintype.card V - 1))
    {v : V} (hv : v ≠ M.base)
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV)
      (show Symmetrify V from M.base) (show Symmetrify V from v))
    (hp : M.labeling.symmPathRead p = 1)
    (hdecomp : ∃ c : Symmetrify V,
      ∃ e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V qV)
        (show Symmetrify V from M.base) c,
      ∃ q : @Quiver.Path (Symmetrify V)
        (@Quiver.symmetrifyQuiver V qV) c (show Symmetrify V from v),
        p = e.toPath.comp q ∧ foldSymmPathAvoid (symmOrientedArrow e) q) :
    ∃ e₀ : AllArrow (V := V),
      ∃ ha : allArrowSource e₀ = M.base,
        ∃ q : @Quiver.Path (Symmetrify V)
          (@Quiver.symmetrifyQuiver V qV)
          ((@Quiver.Symmetrify.of V qV).obj (allArrowTarget e₀))
          ((@Quiver.Symmetrify.of V qV).obj v),
          ∃ hq : foldSymmPathAvoid e₀ q,
            letI : Fintype (foldVertex M.base v) := foldVertexFintype _ _
            letI : Quiver (foldVertex M.base v) :=
              foldQuiver (a := M.base) (b := v) e₀
            letI : HasInvolutiveReverse (foldVertex M.base v) :=
              foldHasReverse (a := M.base) (b := v) e₀
            letI (x y : foldVertex M.base v) : Fintype (x ⟶ y) :=
              foldQuiverHomFintype e₀ x y
            @MarkedBinaryGraph.IsGenerating n G H
                (foldVertex M.base v) _ _
                (foldQuiver (a := M.base) (b := v) e₀)
                (foldHasReverse (a := M.base) (b := v) e₀)
                (foldedMarkedGraphSymm (a := M.base) (b := v)
                  M e₀ ha q hq) ∧
            @MarkedBinaryGraph.WeaklyConnected n G H
                (foldVertex M.base v) _ _
                (foldQuiver (a := M.base) (b := v) e₀)
                (foldHasReverse (a := M.base) (b := v) e₀)
                (foldedMarkedGraphSymm (a := M.base) (b := v)
                  M e₀ ha q hq) ∧
            Fintype.card
                (@AllArrow (foldVertex M.base v)
                  (foldQuiver (a := M.base) (b := v) e₀)) ≤
              2 * (n + Fintype.card (foldVertex M.base v) - 1) ∧
            Fintype.card (foldVertex M.base v) < Fintype.card V ∧
            ReverseFree (V := foldVertex M.base v) := by sorry
