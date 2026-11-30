-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.ng_span_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:42:44.601326+00:00
-- url     : https://prove2.me/submissions/3cbc5492-6779-48ef-a908-2dbef45bda2d

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_94.hex_60.Thm_Formalism_MainNotions_KappaEndpoints_ng_row_coef
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ea.hex_67.Thm_Formalism_MainNotions_BridgeLemma_N_row
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ}
variable {P : FPair H r}
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (Fr : FrameD H r) {g : V ≃ₗ[E] V} (hg : g ∈ Fr.NSet)
    (hint : ∀ (a : Fin r) (b : Fin (r + 1)), H.h (g (Fr.f b)) (Fr.es a) ∈ M.L.O) :
    Submodule.span M.L.O (Set.range fun b => g (Fr.f b)) = Submodule.span M.L.O (Set.range Fr.f) := by
  classical
  choose row h1 h2 h3 using N_row Fr hg
  have hO : ∀ b i, row b i ∈ M.L.O := by
    intro b i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨a, rfl⟩ | rfl
    · rw [← ng_row_coef Fr (h3 b) a]; exact hint a b
    · rcases eq_or_lt_of_le (Fin.le_last b) with hb | hb
      · rw [← hb, h2]; exact M.L.O.one_mem
      · rw [h1 b _ hb]; exact M.L.O.zero_mem
  have smulO : ∀ (S : Submodule M.L.O V) (c : E) (hc : c ∈ M.L.O) (x : V), x ∈ S → c • x ∈ S := by
    intro S c hc x hx
    have : c • x = (⟨c, hc⟩ : M.L.O) • x := rfl
    rw [this]; exact S.smul_mem _ hx
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    show g (Fr.f b) ∈ _
    rw [h3 b]
    exact Submodule.sum_mem _ (fun i _ => smulO _ _ (hO b i) _ (Submodule.subset_span ⟨i, rfl⟩))
  · rw [Submodule.span_le]
    have key : ∀ n : ℕ, ∀ b : Fin (r + 1), b.val < n →
        Fr.f b ∈ Submodule.span M.L.O (Set.range fun b => g (Fr.f b)) := by
      intro n
      induction n with
      | zero => intro b hb; exact absurd hb (Nat.not_lt_zero _)
      | succ n ih =>
        intro b hb
        have e : Fr.f b = g (Fr.f b) - ∑ i ∈ Finset.univ.erase b, row b i • Fr.f i := by
          rw [h3 b, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b), h2 b, one_smul]
          abel
        rw [e]
        refine Submodule.sub_mem _ (Submodule.subset_span ⟨b, rfl⟩) (Submodule.sum_mem _ (fun i hi => ?_))
        have hne : i ≠ b := (Finset.mem_erase.1 hi).1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact smulO _ _ (hO b i) _ (ih i (lt_of_lt_of_le hlt (Nat.lt_succ_iff.1 hb)))
        · rw [h1 b i hgt, zero_smul]; exact Submodule.zero_mem _
    rintro _ ⟨b, rfl⟩
    exact key (b.val + 1) b (Nat.lt_succ_self _)
end Formalism.MainNotions.KappaEndpoints
