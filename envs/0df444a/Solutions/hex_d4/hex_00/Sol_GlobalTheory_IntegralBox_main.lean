-- Prove2me | solution 1 for GlobalTheory.IntegralBox.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:20:00.480319+00:00
-- url     : https://prove2.me/submissions/a26881f7-9f49-4294-b020-679e285431fc

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_dc.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCSt
import Definitions.hex_7a.hex_96.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_BoxProductLinearIndependent
import Definitions.hex_20.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecScalOfPointwise
import Definitions.hex_d6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RankAndGOfIsPowDeg
import Definitions.hex_a6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistedPowerSectionBasisBaseChange
import Definitions.hex_32.hex_30.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsBoxFamilyPowerDegree
import Theorems.hex_09.hex_e6.Thm_GlobalTheory_IntegralBox_span_of_indep_residue
import Theorems.hex_31.hex_ba.Thm_GlobalTheory_IntegralBox_exists_basis
import Theorems.hex_c8.hex_5f.Thm_GlobalTheory_IntegralBox_box_indep
import Theorems.hex_99.hex_82.Thm_GlobalTheory_BoxIndep_box_indep
import Theorems.hex_d7.hex_3a.Thm_GlobalTheory_ZH_BasisBaseChange_isLin_iff
import Theorems.hex_81.hex_1b.Thm_GlobalTheory_rank_and_g_of_isPowDeg
import Theorems.hex_2e.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_DVR_isBoxFamB_boxFamB
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IntegralBox
open GlobalTheory.BoxIndep GlobalTheory.FieldBaseChange
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.IntegralBox
theorem _root_.solution : Laws → Laws2 → Laws4 → TwistBaseChangeStatement → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] (j : ℕ) (D D' : DegPre V) (pD : IsPowDeg D' D j) (k : ℕ), 1 ≤ k → ∀ (α' : D'.X) (β' : D'.SecB k α'), ∃ (l : ℕ) (c : Fin l → V) (f : Fin l → Fin j → ∀ α : D.X, D.SecB k α) (f' : Fin l → ∀ α : D'.X, D'.SecB k α), (∀ a, IsBoxFamB pD k (f' a) (f a)) ∧ ∀ jj, β'.f jj = ∑ a, constFn D'.P.A.hom _ (c a) * (f' a α').f jj := by
  intro _ _ _ hT V _ _ _ _ j D D' pD k hk α' β'
  choose b _ hb using exists_basis (residue V) D hT hk
  obtain ⟨b', hb', -⟩ := exists_basis (residue V) D' hT hk α'
  have hg := (rank_and_g_of_isPowDeg V j D D' pD).2
  let e : Fin (k ^ D'.P.g) ≃ (Fin j → Fin (k ^ D.P.g)) := Fintype.equivOfCardEq (by
    simp [hg, ← pow_mul, mul_comm])
  obtain ⟨c, hc⟩ := span_of_indep_residue (pullBC (residue V) D' k α') b'
    (fun n => boxFamB pD k (fun i α => b α (e n i)) α') hb' (fun c hc => by
      have := box_indep (residue V) pD b hb α' (fun a => c (e.symm a)) (by
        rw [← hc, ← e.sum_comp]
        simp only [Equiv.symm_apply_apply])
      funext n
      simpa using congrFun this (e n)) β'
  exact ⟨_, c, fun n i α => b α (e n i), fun n => boxFamB pD k (fun i α => b α (e n i)),
    fun n => isBoxFamB_boxFamB pD k _, (ZH.BasisBaseChange.isLin_iff D'.P.A.hom _ c β').2 hc⟩
end GlobalTheory.IntegralBox
