-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.integral_lattice_bidual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:04:45.645525+00:00
-- url     : https://prove2.me/submissions/12c8cee8-2ad4-4e91-97d4-427510374b23

import Definitions.hex_c0.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ContragredientIrreducibleGeneratedByHighestWeigh
import Definitions.hex_41.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightEntriesBetweenExtremeHighest
import Definitions.hex_ed.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DeltaIntegralEnvelopingStable
import Definitions.hex_82.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DividedPowerReverseDividedPowerEqSelf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution : LatticeBiduality := by
  classical
  intro O _ _ _ V _ _ _ _ M hfg hspan
  have hinj : Function.Injective (algebraMap O (KK O)) := IsFractionRing.injective O (KK O)
  ext x
  constructor
  · intro hx φ hφ
    exact hφ x hx
  · intro hx
    have : Module.Finite O M := Module.Finite.iff_fg.2 hfg
    have htf : Module.IsTorsionFree O V := by
      refine Module.IsTorsionFree.of_smul_eq_zero fun c y h => ?_
      rw [← algebraMap_smul (KK O) c y, smul_eq_zero] at h
      rcases h with h | h
      · exact Or.inl (hinj (by rw [h, map_zero]))
      · exact Or.inr h
    have htfM : Module.IsTorsionFree O M :=
      Function.Injective.moduleIsTorsionFree (M.subtype) (Submodule.injective_subtype M) (fun _ _ => rfl)
    obtain ⟨d, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := O) (M := M)
    set bV : Fin d → V := fun i => (b i : V) with hbV
    have hMspan : Submodule.span O (Set.range bV) = M := by
      have h1 : Set.range bV = M.subtype '' Set.range b := by
        rw [← Set.range_comp]; rfl
      rw [h1, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
    have hLIO : LinearIndependent O bV :=
      b.linearIndependent.map' M.subtype (Submodule.ker_subtype M)
    have hLIK : LinearIndependent (KK O) bV := (LinearIndependent.iff_fractionRing O (KK O)).1 hLIO
    have hsp : ⊤ ≤ Submodule.span (KK O) (Set.range bV) := by
      rw [← hspan]
      refine Submodule.span_le.2 ?_
      intro y hy
      rw [SetLike.mem_coe, ← hMspan] at hy
      exact Submodule.span_le_restrictScalars O (KK O) _ hy
    let Bs : Module.Basis (Fin d) (KK O) V := Module.Basis.mk hLIK hsp
    have hBs : ∀ i, Bs i = bV i := fun i => Module.Basis.mk_apply hLIK hsp i
    have hcoord : ∀ i, ∀ y ∈ M, Bs.coord i y ∈ Set.range (algebraMap O (KK O)) := by
      intro i y hy
      rw [← hMspan] at hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨j, rfl⟩ := hz
        rw [← hBs j, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
        split_ifs
        · exact ⟨1, map_one _⟩
        · exact ⟨0, map_zero _⟩
      | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
      | add y z _ _ hy hz =>
        obtain ⟨a, ha⟩ := hy
        obtain ⟨c, hc⟩ := hz
        exact ⟨a + c, by rw [map_add, map_add, ha, hc]⟩
      | smul a y _ hy =>
        obtain ⟨c, hc⟩ := hy
        exact ⟨a * c, by rw [← algebraMap_smul (KK O) a y, map_smul, map_mul, hc, smul_eq_mul]⟩
    have hxs : x = ∑ i, Bs.coord i x • Bs i := (Bs.sum_repr x).symm
    rw [SetLike.mem_coe, hxs]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨c, hc⟩ := hx (Bs.coord i) (hcoord i)
    rw [← hc, algebraMap_smul, hBs]
    exact Submodule.smul_mem _ _ (b i).2
end Formalism.MainNotions.G.ColumnFamilies
