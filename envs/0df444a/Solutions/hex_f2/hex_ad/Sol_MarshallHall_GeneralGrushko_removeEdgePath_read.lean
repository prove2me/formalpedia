-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.removeEdgePath_read
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:29:58.477062+00:00
-- url     : https://prove2.me/submissions/cfa388f0-9186-4433-b086-1a43618d8849

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_80.hex_42.Def_MarshallHall_GrushkoRemove
import Theorems.hex_53.hex_43.Thm_MarshallHall_GeneralGrushko_removeEdgePath_of_retained
import Theorems.hex_18.hex_b0.Thm_MarshallHall_GeneralGrushko_removePath_nil
import Theorems.hex_d4.hex_26.Thm_MarshallHall_GeneralGrushko_removePath_cons
import Theorems.hex_00.hex_a1.Thm_MarshallHall_GeneralGrushko_removePotential_eq_vertex
import Theorems.hex_09.hex_eb.Thm_MarshallHall_GeneralGrushko_removePotential_eq_one_of_ne
import Theorems.hex_d0.hex_f4.Thm_MarshallHall_GeneralGrushko_removeEdgeLabel_read
import Theorems.hex_ea.hex_f3.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_pathRead_cast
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


attribute [local simp] MarshallHall.GeneralGrushko.removePath_nil
attribute [local simp] MarshallHall.GeneralGrushko.removePath_cons
attribute [local simp] MarshallHall.GeneralGrushko.removePotential_eq_vertex
attribute [local simp] MarshallHall.GeneralGrushko.removePotential_eq_one_of_ne

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {v : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (ha : allArrowSource e₀ = v)
    (hn : allArrowTarget e₀ ≠ v) (color : Bool)
    (hmono : MonochromaticVertex L v color)
    {x y : V} (e : x ⟶ y) :
    (@BinaryLabelling.pathRead G H (RemovedVertex v) _ _
      (removeQuiver e₀ ha hn) (removeHasReverse e₀ ha hn)
      (removeLabelling L e₀ ha hn color hmono) _ _
      (removeEdgePath e₀ ha hn e)) =
      (removePotential (v := v) L e₀ color x)⁻¹ *
        separatedMap (L.label e) *
        removePotential (v := v) L e₀ color y := by
  classical
  by_cases he₀ : allArrowOf e = e₀
  · have hs : x = v := by
      calc
        x = allArrowSource (allArrowOf e) := rfl
        _ = allArrowSource e₀ := congrArg allArrowSource he₀
        _ = v := ha
    have ht : y = allArrowTarget e₀ := by
      calc
        y = allArrowTarget (allArrowOf e) := rfl
        _ = allArrowTarget e₀ := congrArg allArrowTarget he₀
    have hty : y ≠ v := by simpa [ht] using hn
    have hlabel : L.label e = allArrowLabel L e₀ := by
      calc
        L.label e = allArrowLabel L (allArrowOf e) := rfl
        _ = allArrowLabel L e₀ := congrArg (allArrowLabel L) he₀
    have hpath :
        (@BinaryLabelling.pathRead G H (RemovedVertex v) _ _
          (removeQuiver e₀ ha hn) (removeHasReverse e₀ ha hn)
          (removeLabelling L e₀ ha hn color hmono) _ _
          (removeEdgePath e₀ ha hn e)) = 1 := by
      simp [removeEdgePath, removeDeletedPath, removeDeletedPath_forward,
        he₀, BinaryLabelling.pathRead_cast, BinaryLabelling.pathRead_nil]
    have hpx : removePotential (v := v) L e₀ color x =
        separatedMap (allArrowLabel L e₀) := by
      rw [hs]
      simp
    have hpy : removePotential (v := v) L e₀ color y = 1 :=
      removePotential_eq_one_of_ne L e₀ color hty
    rw [hpath, hpx, hpy, hlabel]
    simp [separatedMap_factorWordInv]
  · by_cases her : allArrowOf e = allArrowReverse e₀
    · have hs : x = allArrowTarget e₀ := by
        calc
          x = allArrowSource (allArrowOf e) := rfl
          _ = allArrowSource (allArrowReverse e₀) := congrArg allArrowSource her
          _ = allArrowTarget e₀ := by simp
      have ht : y = allArrowSource e₀ := by
        calc
          y = allArrowTarget (allArrowOf e) := rfl
          _ = allArrowTarget (allArrowReverse e₀) := congrArg allArrowTarget her
          _ = allArrowSource e₀ := by simp
      have hsx : x ≠ v := by simpa [hs] using hn
      have hneq : allArrowReverse e₀ ≠ e₀ := by
        intro h
        apply he₀
        exact her.trans h
      have hlabel : L.label e = factorWordInv (allArrowLabel L e₀) := by
        calc
          L.label e = allArrowLabel L (allArrowOf e) := rfl
          _ = allArrowLabel L (allArrowReverse e₀) :=
            congrArg (allArrowLabel L) her
          _ = factorWordInv (allArrowLabel L e₀) := by
            change L.label (Quiver.reverse (allArrowHom e₀)) =
              factorWordInv (L.label (allArrowHom e₀))
            exact L.reverse_label (allArrowHom e₀)
      have hpath :
          (@BinaryLabelling.pathRead G H (RemovedVertex v) _ _
            (removeQuiver e₀ ha hn) (removeHasReverse e₀ ha hn)
            (removeLabelling L e₀ ha hn color hmono) _ _
            (removeEdgePath e₀ ha hn e)) = 1 := by
        simp [removeEdgePath, removeDeletedPath, removeDeletedPath_backward,
          he₀, her, hneq, BinaryLabelling.pathRead_cast,
          BinaryLabelling.pathRead_nil]
      have hpx : removePotential (v := v) L e₀ color x = 1 :=
        removePotential_eq_one_of_ne L e₀ color hsx
      have hpy : removePotential (v := v) L e₀ color y =
          separatedMap (allArrowLabel L e₀) := by
        rw [ht, ha]
        simp
      rw [hpath, hpx, hpy, hlabel]
      simp [separatedMap_factorWordInv]
    · rw [removeEdgePath_of_retained e₀ ha hn e he₀ her]
      simp only [BinaryLabelling.pathRead_toPath]
      change separatedMap (removeEdgeLabel L e₀ ha hn color hmono
          ⟨allArrowOf e, he₀, her⟩) =
        (removePotential (v := v) L e₀ color x)⁻¹ *
          separatedMap (L.label e) *
          removePotential (v := v) L e₀ color y
      simpa only [allArrowLabel, allArrowSource_of, allArrowTarget_of,
        allArrowHom_of] using
        (removeEdgeLabel_read L e₀ ha hn color hmono
          ⟨allArrowOf e, he₀, her⟩)
end MarshallHall.GeneralGrushko
