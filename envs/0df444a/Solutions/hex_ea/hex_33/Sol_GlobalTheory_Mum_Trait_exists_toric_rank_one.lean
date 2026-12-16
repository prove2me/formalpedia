-- Prove2me | solution 1 for GlobalTheory.Mum.Trait.exists_toric_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:20:22.495041+00:00
-- url     : https://prove2.me/submissions/f437bbf5-44d4-4f68-920a-227a32a87033

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_ea.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLinearHomPull
import Definitions.hex_13.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaArc
import Definitions.hex_71.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotIsThetaOfNonunit
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Theorems.hex_8e.hex_5a.Thm_GlobalTheory_Mum_LabCover_exists_trait
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_08.hex_4b.Thm_GlobalTheory_ArcLocus_exists_trait
import Theorems.hex_f5.hex_eb.Thm_GlobalTheory_ClosedPol_exists_trait
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_c9.hex_31.Thm_GlobalTheory_FrameBasis_exists_trait
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_c2.hex_4f.Thm_GlobalTheory_Mum_Has_labCover
import Theorems.hex_8f.hex_2c.Thm_GlobalTheory_Mum_LabCover_exists_toric_rank_one
import Theorems.hex_5c.hex_ab.Thm_GlobalTheory_Mum_base_powerSeries
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_e7.hex_c4.Thm_GlobalTheory_ThetaClosure_exists_trait
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Mum
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {D : DegData R (maximalIdeal R)}
attribute [instance] Trait.grp Trait.comm
namespace GlobalTheory.Mum
namespace Trait
theorem _root_.solution : ∃ (D : DegData (PowerSeries ℚ) (maximalIdeal (PowerSeries ℚ))) (C : LabCover D)
    (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsLocalRing W), Module.finrank ℤ D.toPre.X = 1 ∧ Nonempty (Trait C W) := by
  obtain ⟨D, hr, h, -, -⟩ := LabCover.exists_toric_rank_one
  have hu : IsUnit ((3 : ℕ) : PowerSeries ℚ) := by
    rw [← map_natCast (algebraMap ℚ (PowerSeries ℚ))]
    exact (IsUnit.mk0 _ (by norm_num)).map _
  obtain ⟨C, h₁, -⟩ := h.labCover base_powerSeries 3 Nat.prime_three (by decide) hu
  have hW : GlobalTheory.LN.CDvr (PowerSeries ℚ) := ⟨inferInstance, base_powerSeries.1.2.2.2, base_powerSeries.2⟩
  have hx : ∃ ξ : Sp (PowerSeries ℚ) ⟶ C.toModif.S, ξ ≫ C.toModif.π = spMap (RingHom.id _) := by
    rw [h₁]; exact ⟨spMap (RingHom.id _), Category.comp_id _⟩
  obtain ⟨ξ, hξ⟩ := hx
  obtain ⟨W', _, _, _, io, T, -⟩ := C.exists_trait _ hW (RingHom.id _) ξ Function.injective_id inferInstance hξ
  exact ⟨D, C, W', _, _, _, hr, ⟨T⟩⟩
end Trait
end GlobalTheory.Mum
