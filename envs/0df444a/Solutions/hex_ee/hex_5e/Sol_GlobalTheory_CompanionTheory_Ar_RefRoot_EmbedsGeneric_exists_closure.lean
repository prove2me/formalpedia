-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RefRoot.EmbedsGeneric.exists_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:05:40.917067+00:00
-- url     : https://prove2.me/submissions/044e8cca-f59a-4489-8ce0-381bda2586e0

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_72.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptBirationalArithVarStatement
import Definitions.hex_03.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AmpleOfSingleCoordBlockStatement
import Definitions.hex_fb.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SameOrbitOfProportionalCoordsStatement
import Definitions.hex_67.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicAtlasCoordCompatStatement
import Definitions.hex_62.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicConstantsInRangeStatement
import Definitions.hex_25.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPushAlongMapStatement
import Definitions.hex_67.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicInverseChartValueStatement
import Definitions.hex_1f.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EffectiveScaledWeightOfRetraction
import Theorems.hex_83.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_RefRoot_mem_regAt_genCpt
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_2d.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_TieArith_mem_regAt_genCpt
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_e2.hex_e7.Thm_P2M_UpperTheory_Reformulated_B_ExistsValuationSubLeOne_exists_valuation_sub_le_one__2c694883c8a0
import Theorems.hex_77.hex_4f.Thm_P2M_UpperTheory_Reformulated_B_ValuationSubringDominantCoordinate_main__858607b9c790


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RefRoot
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] [CharZero Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.RefRoot
namespace EmbedsGeneric
theorem _root_.solution {κ : Type} {x : κ → Ω} (h : IsCptGen ξ) (he : EmbedsGeneric ξ x) :
    Nonempty κ ∧ Subfield.closure (Set.range fun ij : κ × κ => x ij.1 / x ij.2) = ⊤ := by
  have hc : ∀ r : ℕ, r.Prime → ¬ InFibre ξ r (genCpt ξ) := fun r hr hf =>
    hf ⟨Nat.cast_ne_zero.2 hr.ne_zero, mem_regAt_genCpt h _, mem_regAt_genCpt h _⟩
  obtain ⟨⟨i, hi⟩, h2⟩ := he (genCpt ξ) hc
  refine ⟨⟨i⟩, ?_⟩
  rw [eq_top_iff]
  intro a _
  obtain ⟨s, hs, hu, hsa⟩ := (h2 i hi).1 a (mem_regAt_genCpt h a)
  have hle : ∀ b ∈ Algebra.adjoin ℚ (Set.range fun j => x j / x i),
      b ∈ Subfield.closure (Set.range fun ij : κ × κ => x ij.1 / x ij.2) := by
    intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem b hb =>
      obtain ⟨j, rfl⟩ := hb
      exact Subfield.subset_closure ⟨(j, i), rfl⟩
    | algebraMap r =>
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ r
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
  have e : a = s * a / s := by rw [mul_div_cancel_left₀ _ hu.1]
  rw [e]
  exact div_mem (hle _ hsa) (hle _ hs)
end EmbedsGeneric
end GlobalTheory.CompanionTheory.Ar.RefRoot
