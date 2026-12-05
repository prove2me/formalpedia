-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.isTraceSection_of_active_piece_ranks
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T10:04:16.499396+00:00
-- url     : https://prove2.me/submissions/bbce9dc8-3160-4e89-9287-a921de92f6e4

import Mathlib
import Definitions.hex_05.hex_4e.Def_WeilConjectures_Etale_TraceFlatGluing
import Definitions.hex_39.hex_63.Def_WeilConjectures_Etale_FinitePushforwardStalkHeavy1
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Theorems.hex_8a.hex_5e.Thm_WeilConjectures_Etale_TraceFlat_finsum_geometricFibreWeight_of_spec
import Theorems.hex_d3.hex_32.Thm_WeilConjectures_Etale_TraceFlat_isClosedImmersion_of_disjointCover
import Theorems.hex_5c.hex_08.Thm_WeilConjectures_Etale_TraceFlat_traceComponent_of_piece
import Theorems.hex_a4.hex_da.Thm_WeilConjectures_Etale_TraceFlat_weightedStalkTrace_eq_partitionSum

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.isTraceSection_of_active_piece_ranks`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.TraceFormula.Finiteness (germ)

namespace WeilConjectures.Etale.TraceFlat

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  (F : SmallEtaleAbelianSheaf Y) (V : Y.Etale)

local notation "G" => Functor.obj (smallEtalePullback f) F
local notation "H" => Functor.obj (smallEtalePushforward f) G
local notation "Z" => Functor.obj (smallEtaleBaseChange f) V
local notation "p" => pullback.fst V.hom f

set_option backward.isDefEq.respectTransparency.types false in

/-- Trace sections from a disjoint cover by pieces of constant degree -/
theorem _root_.solution {I : Type*} [Finite I]
    {P : I → X.Etale} (i : ∀ j, P j ⟶ (Z))
    (hi : ∀ j, IsOpenImmersion (i j).left)
    (hc : ⋃ j, Set.range (i j).left = Set.univ)
    (hd : ∀ j k, j ≠ k → Disjoint (Set.range (i j).left) (Set.range (i k).left))
    (d : I → ℕ)
    (a : ToType ((H).obj.obj (op V))) (b : I → ToType (F.obj.obj (op V)))
    (hr : ∀ j, b j = 0 ∨ (Flat ((i j).left ≫ p) ∧
      ∀ y : V.left, ((i j).left ≫ p).finrank y = d j))
    (ha : ∀ j, (G).obj.map (i j).op a = (G).obj.map (i j).op
      (((smallEtalePullbackPushforwardAdjunction f).unit.app F).hom.app (op V) (b j))) :
    IsTraceSection f F a (∑ᶠ j, d j • b j) := by
  classical
  have hpFin : IsFinite p := MorphismProperty.pullback_fst (P := @IsFinite) V.hom f inferInstance
  have hclosed : ∀ j, IsClosedImmersion (i j).left :=
    isClosedImmersion_of_disjointCover (fun j ↦ (i j).left) hi hc hd
  have hf (j : I) : IsFinite ((i j).left ≫ p) := by
    exact MorphismProperty.comp_mem @IsFinite (i j).left p
      ((IsClosedImmersion.iff_isFinite_and_mono _).mp (hclosed j)).1 hpFin
  let : Fintype I := Fintype.ofFinite _
  intro K _ _ s x
  have aux (q : Spec (.of K) ⟶ V.left) (r : Spec (.of K) ⟶ Y)
      (hqr : q ≫ V.hom = r) (y : (Scheme.pointSmallEtale r).fiber.obj V)
      (hy : y.left = q) :
      germ F y (∑ᶠ j, d j • b j) =
        weightedStalkTrace f r F (fibreWeight f r) (germ H y a) := by
    subst r
    have hx : y = (Over.homMk q rfl :
        (Scheme.pointSmallEtale (q ≫ V.hom)).fiber.obj V) := Over.OverMorphism.ext hy
    rw [hx]
    let s := q ≫ V.hom
    let x : (Scheme.pointSmallEtale s).fiber.obj V := Over.homMk q rfl
    let h := (IsPullback.of_hasPullback V.hom f).flip
    let J (j : I) := FibPt ((i j).left ≫ p) q
    let : ∀ j, Finite (J j) := fun j ↦ by
      letI : IsFinite ((i j).left ≫ p) := hf j
      exact fibPt_finite
    let e₁ : (Σ j, J j) ≃ FibPt p q :=
      Equiv.ofBijective _ (piecePoint_bijective p q (fun j ↦ (i j).left) hi hc hd)
    let e := e₁.trans (fibPtEquiv h q)
    let d' (j : I) := ∑ᶠ u : J j, fibreWeight f s (e ⟨j, u⟩)
    have hw (j : I) : d' j • germ F x (b j) = d j • germ F x (b j) := by
      rcases hr j with hzero | ⟨hflat, hrank⟩
      · simp only [hzero, germ, map_zero, nsmul_zero]
      · letI : IsFinite p := hpFin
        have h₁ : d' j = ((i j).left ≫ p).finrank (q default) := by
          exact (finsum_congr fun u : J j ↦
            (fibreWeight_baseChange f p q h (piecePoint p q (i j).left u)).symm).trans
              (@finsum_pieceWeight _ _ _ p K _ q (i j).left
                hpFin (hf j) inferInstance (hi j) hflat)
        exact congrArg (fun n : ℕ ↦ n • germ F x (b j)) (h₁.trans (hrank (q default)))
    have hb (j : I) (u : J j) : traceComponent f s F (e ⟨j, u⟩) (germ H x a) =
        germ F x (b j) :=
      traceComponent_of_piece f F V (i j) a (b j) (ha j) q u
    have hsum := weightedStalkTrace_eq_partitionSum f s F e (germ H x a)
      (fun j ↦ germ F x (b j)) d' (fun _ ↦ rfl) hb
    refine Eq.trans ?_ ((finsum_congr hw).symm.trans hsum.symm)
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    let m := (Scheme.pointSmallEtale s).toPresheafFiber V x F.obj
    change m.hom (∑ j, d j • b j) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ m.hom.map_nsmul (d j) (b j)

  exact aux x.left s (Over.w x) x rfl

end WeilConjectures.Etale.TraceFlat
end

end
