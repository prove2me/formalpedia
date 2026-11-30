-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.ngs_mem_NSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:58:41.565819+00:00
-- url     : https://prove2.me/submissions/be6ad9b3-e64c-4622-be7a-0b3a4885706d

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
import Theorems.hex_c5.hex_e3.Thm_Formalism_MainNotions_KappaEndpoints_ngs_perp_span
import Theorems.hex_0f.hex_6b.Thm_Formalism_MainNotions_KappaEndpoints_ngs_low_sub
import Theorems.hex_e3.hex_54.Thm_Formalism_MainNotions_KappaEndpoints_ngs_fix
import Theorems.hex_8e.hex_3c.Thm_Formalism_MainNotions_BridgeLemma_Fj_mono
import Theorems.hex_a3.hex_c7.Thm_Formalism_MainNotions_BridgeLemma_Fj_r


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
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (Fr : FrameD H r) (f' : Fin (r + 1) → V) (s : V ≃ₗ[E] V) (hs : IsUnitary H s)
    (C : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (hC : NgLow C) (hsf : ∀ a, s (Fr.f a) = ∑ c, C a c • Fr.f c)
    (hsf' : ∀ b, s (f' b) ∈ Submodule.span E (Set.range f'))
    (hinj : ∀ γ : Fin (r + 1) → E, (∀ a, ∑ b, γ b * H.h (f' b) (Fr.f a) = 0) → γ = 0)
    (hdec : ∀ v : V, ∃ μ ∈ Submodule.span E (Set.range Fr.f), ∃ μ' ∈ Submodule.span E (Set.range f'), ∃ k : V,
      v = μ + μ' + k ∧ (∀ b, H.h k (Fr.f b) = 0) ∧ s k = k) : s ∈ Fr.NSet := by
  have L1 : ∀ a, s (Fr.f a) - Fr.f a ∈ Fr.Fj a.val := fun a => by rw [hsf]; exact ngs_low_sub Fr C hC a
  refine ⟨hs, fun j hj v hv => ?_, fun v hv => ?_⟩
  · have hle : Fr.Fj j ≤ (Fr.Fj (j - 1)).comap ((s : V →ₗ[E] V) - LinearMap.id) := by
      show Submodule.span E (Fr.e '' {a | a.val < j}) ≤ _
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, ha, rfl⟩
      show s (Fr.e a) - Fr.e a ∈ Fr.Fj (j - 1)
      have ha' : a.val < j := ha
      exact Fj_mono Fr (by show a.val ≤ j - 1; omega) (L1 a.castSucc)
    exact hle hv
  · obtain ⟨μ, hμ, μ', hμ', k, rfl, hk, hsk⟩ := hdec v
    have hμX : s μ - μ ∈ H.X Fr.f := by
      have hle : Submodule.span E (Set.range Fr.f) ≤ (H.X Fr.f).comap ((s : V →ₗ[E] V) - LinearMap.id) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨a, rfl⟩
        show s (Fr.f a) - Fr.f a ∈ H.X Fr.f
        rw [← Fj_r]
        exact Fj_mono Fr (Nat.lt_succ_iff.1 a.2) (L1 a)
      exact hle hμ
    have hμ'e : ∀ a : Fin (r + 1), a.val < r → H.h μ' (Fr.f a) = 0 := by
      intro a har
      have hne : a ≠ Fin.last r := fun h => by rw [h] at har; exact lt_irrefl _ har
      have hmem : Fr.f a ∈ H.X Fr.f := Submodule.subset_span ⟨⟨a.val, har⟩, congrArg Fr.f (Fin.ext rfl)⟩
      have h0 := hv (Fr.f a) hmem
      rw [H.h_add_left, H.h_add_left, hk, add_zero] at h0
      have h1 : H.h μ (Fr.f a) = 0 := by
        rw [H.h_herm (Fr.f a) μ, ngs_perp_span Fr.f (fun j => Fr.h_iso a j (Or.inl hne)) hμ, map_zero]
      rwa [h1, zero_add] at h0
    have hfix : s μ' = μ' := ngs_fix Fr f' s hs C hC hsf hsf' hinj hμ' hμ'e
    have e : s (μ + μ' + k) - (μ + μ' + k) = s μ - μ := by rw [map_add, map_add, hfix, hsk]; abel
    rw [e]
    exact hμX
end Formalism.MainNotions.KappaEndpoints
