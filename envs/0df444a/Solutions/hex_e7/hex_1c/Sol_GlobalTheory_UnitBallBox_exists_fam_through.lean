-- Prove2me | solution 1 for GlobalTheory.UnitBallBox.exists_fam_through
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:58:14.023952+00:00
-- url     : https://prove2.me/submissions/3517cd04-ca34-4898-aae2-82aae41d7db4

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_39.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsFamRep
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_dc.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCSt
import Definitions.hex_74.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsLeastOfDiscrete
import Definitions.hex_da.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsRepresentativesModNsmul
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfEq
import Definitions.hex_2a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FamEqOnClassOfEq
import Definitions.hex_31.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LinOfSval
import Definitions.hex_b7.hex_62.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsBoxFamilyMultilinearMapStatement
import Definitions.hex_4e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsBoxFamilyPowerDegreeStatement
import Definitions.hex_ff.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFamThrough
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Theorems.hex_0c.hex_a8.Thm_GlobalTheory_UnitBallBox_exists_secScal
import Theorems.hex_28.hex_40.Thm_GlobalTheory_exists_representatives_mod_nsmul
import Theorems.hex_be.hex_50.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_GC_fam__eq_3a137bedd551
import Theorems.hex_e1.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_DVR_UUA_exists_fam_rep
import Theorems.hex_20.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_n1a
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.UnitBallBox
theorem solution (hG : GlobalFnsSt) {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    {ϖ : V} (hϖ : Irreducible ϖ) (D : DegData V (maximalIdeal V)) {Q : D.toPre.X → ℤ} (hQ : QForm.IsQ D.toPre ϖ Q)
    (F : Type) [Field F] [Algebra (FractionRing V) F] {v : AddValuation F (WithTop ℚ)} (hv : ValOver ϖ F v)
    {k : ℕ} (hk : 1 ≤ k) (α : D.toPre.X) (σ : D.toPre.SecB k α) :
    ∃ s : Fam D.toPre F k, GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre F α) (DegPre.famε k) (s.s α)
      (D.toPre.famφB α) (DegPre.famε k) σ (DegPre.prB D.toPre F).left 1 ∧
      (∀ β, (∀ mu, α + k • mu ≠ β) → ∀ jj, (s.s β).f jj = 0) ∧
      ∀ t : F, ((((Q α : ℚ) / k : ℚ)) : WithTop ℚ) ≤ v t → NuGe D Q F v k (t • s) 0 := by
  classical
  obtain ⟨hinj, e, he⟩ := exists_representatives_mod_nsmul D.toPre.X k hk
  obtain ⟨σF, hσ⟩ := exists_secScal D.toPre.P.isLB σ (DegPre.prB D.toPre F).left (DegPre.famφ D.toPre F α)
    (funext fun i => GC.famφ_eq D.toPre F α i)
  obtain ⟨s, hs₁, hs₀⟩ := UUA.exists_fam_rep (F := F) hG D.tau_bimult k α
    (fun x y h => hinj x y (add_left_cancel h)) σF
  refine ⟨s, hs₁ ▸ hσ, hs₀, fun t ht => ?_⟩
  rw [n1a V ϖ hϖ D Q hQ F v hv k hk
    (insert α ((Finset.univ.image e).filter fun β => ∀ mu, α + k • mu ≠ β)) (fun χ => ?_) (t • s) 0]
  · intro β hβ
    rcases Finset.mem_insert.1 hβ with rfl | hβ
    · refine ⟨1, fun _ => t, fun _ => σ, fun _ => σF, fun _ => hσ, fun _ => by rwa [zero_add], fun jj => ?_⟩
      rw [Fin.sum_univ_one, smul_f, hs₁]
      rfl
    · refine ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun jj => ?_⟩
      rw [smul_f, hs₀ β (Finset.mem_filter.1 hβ).2 jj, mul_zero, Fin.sum_univ_zero]
  · obtain ⟨i, ⟨m, rfl⟩, -⟩ := he χ
    by_cases h : ∀ mu, α + k • mu ≠ e i
    · exact ⟨e i, Finset.mem_insert_of_mem
        (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), h⟩), m, rfl⟩
    · push_neg at h
      obtain ⟨mu, hmu⟩ := h
      exact ⟨α, Finset.mem_insert_self _ _, mu + m, by rw [← hmu, smul_add, add_assoc]⟩
