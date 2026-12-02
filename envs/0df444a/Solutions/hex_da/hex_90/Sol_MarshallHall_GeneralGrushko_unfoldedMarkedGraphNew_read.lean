-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfoldedMarkedGraphNew_read
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:29:41.794483+00:00
-- url     : https://prove2.me/submissions/256d8c6f-d068-4c88-814c-e54000743b64

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
import Theorems.hex_f5.hex_c4.Thm_MarshallHall_GeneralGrushko_unfoldSwitchOldNew_read
import Theorems.hex_1a.hex_9c.Thm_MarshallHall_GeneralGrushko_unfoldSwitchNewOld_read
import Theorems.hex_5f.hex_a6.Thm_MarshallHall_GeneralGrushko_unfoldedMarkedGraph_read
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
    (ha : allArrowSource e₀ = M.base) (i : Fin n) :
    (@MarkedBinaryGraph.read n G H (UnfoldVertex (allArrowSource e₀)) _ _
      (unfoldQuiver M.labeling e₀) (unfoldHasReverse M.labeling e₀)
      (unfoldedMarkedGraphNew M e₀ ha)) i = M.read i := by
  letI : Quiver (UnfoldVertex (allArrowSource e₀)) :=
    unfoldQuiver M.labeling e₀
  letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
    unfoldHasReverse M.labeling e₀
  have hbase :
      (unfoldedMarkedGraph M e₀ ha).base = unfoldOld (allArrowSource e₀) := rfl
  let oldLoop : @Quiver.Path (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver M.labeling e₀)
      (unfoldOld (allArrowSource e₀))
      (unfoldOld (allArrowSource e₀)) :=
    @Quiver.Path.cast (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver M.labeling e₀)
      (unfoldedMarkedGraph M e₀ ha).base
      (unfoldedMarkedGraph M e₀ ha).base
      (unfoldOld (allArrowSource e₀))
      (unfoldOld (allArrowSource e₀)) hbase hbase
      ((unfoldedMarkedGraph M e₀ ha).loops i)
  have holdread :
      (unfoldLabelling M.labeling e₀).pathRead
          ((unfoldedMarkedGraph M e₀ ha).loops i) = M.read i := by
    exact unfoldedMarkedGraph_read M e₀ ha i
  change (unfoldLabelling M.labeling e₀).pathRead
      ((unfoldSwitchNewOld M.labeling e₀).comp
        (oldLoop.comp
        (unfoldSwitchOldNew M.labeling e₀))) = M.read i
  rw [BinaryLabelling.pathRead_comp, BinaryLabelling.pathRead_comp,
    unfoldSwitchNewOld_read, BinaryLabelling.pathRead_cast,
    holdread, unfoldSwitchOldNew_read]
  simp
end MarshallHall.GeneralGrushko
