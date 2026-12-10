-- Prove2me | solution 2 for GlobalTheory.ChF.exists_htd_characters_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T08:14:12.816488+00:00
-- url     : https://prove2.me/submissions/55456c3b-43fe-483e-a634-765026b59bf1

import Mathlib
import Definitions.hex_ef.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartFH
import Definitions.hex_0c.hex_c7.Def_ReciprocityTheory_DualLattices_TowerZeroSurjective
import Definitions.hex_f4.hex_79.Def_ReciprocityTheory_DualLattices_LinPairStatement
import Definitions.hex_ab.hex_00.Def_ReciprocityTheory_DualLattices_LengthDegreeAbelianVariety
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_59.hex_e7.Def_ReciprocityTheory_DualLattices_SubMemOfCompat
import Definitions.hex_11.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_GenericFiberCubeInclusion
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_b5.hex_41.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_IsEigBasisIff
import Definitions.hex_0c.hex_90.Def_ReciprocityTheory_DualLattices_ExistsPrimitiveRoot
import Definitions.hex_b6.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HodgeTateDatumHypothesesPeriodTower
import Definitions.hex_38.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HopfPointMem
import Definitions.hex_13.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NilpotentChartBaseChangeFormalGroupStatement
import Definitions.hex_83.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsHodgeTateDatumFormalGroupCharactersStatement
import Definitions.hex_ee.hex_50.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FormalGroupLawJacobianExtensionChangeCoeffStatement
import Definitions.hex_8a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPolarisedAbelianSchemeBaseChangeRingActionStatement
import Definitions.hex_23.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsHodgeTateDatumPolarisedAbelianCharacters
import Theorems.hex_ab.hex_fd.Thm_GlobalTheory_ChF_hodgeTateSetting_ainfTower_of_isPrimitiveRoot
import Theorems.hex_29.hex_9b.Thm_GlobalTheory_ChF_htd_dim_zero
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_16.hex_3d.Thm_GlobalTheory_T_exists_hodgeTateDatum_formalGroupCharacters
import Theorems.hex_33.hex_70.Thm_GlobalTheory_T_exists_polarisedAbelianScheme_baseChange_ringAction
import Theorems.hex_1b.hex_4f.Thm_GlobalTheory_T_formalGroupLaw_jacobian_extension_changeCoeff
import Theorems.hex_46.hex_4a.Thm_GlobalTheory_T_nilpotentChart_baseChange_formalGroup
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_eb.hex_c4.Thm_ReciprocityTheory_PGsh_exists_eps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TensorProduct Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.Be2 GlobalTheory.ChF
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChF
namespace GlobalTheory.ChF
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C], v.Integers O → ∀ [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [Algebra ℤ_[p] O] (T : Type) [CommRing T] [IsNoetherianRing T] (io : T →+* O) (P : Out.PolAV (Spec (CommRingCat.of T))) (g : ℕ), P.g = g → ∀ (OE : Type) [CommRing OE] [StarRing OE] (o : P.OAct OE) (F : FGLaw T g) (X : Fam P.A g), NilChart P.A F.F X → ∀ α : OE → Fin g → PS T 1 g, (∀ a, Reads X X (o.act a) (α a)) → ∃ (cp : O) (_ : HodgeTateSetting p v O (ℤ_[p] ⊗[ℤ] OE) (sigE p OE) cp) (H : HodgeTateDatum p g v O (ℤ_[p] ⊗[ℤ] OE) (sigE p OE) cp) (S : Matrix (Fin g) (Fin g) O), H.P = 0 ∧ H.PL = 0 ∧ IsUnit S ∧ (∀ a : OE, lin (fun j => MvPowerSeries.map io (α a j)) * S = S * H.ρL (1 ⊗ₜ[ℤ] a)) ∧ ∀ i, ∃ u : PS O 1 g, IsCh (F.mapF io) u ∧ Sᵀ *ᵥ dl u = fun l => H.Ht l i := by
  intro p _ C _ _ _ v O _ _ hv _ _ _ T _ _ io P g hg OE _ _ o F X hX α hα
  rcases Nat.eq_zero_or_pos g with h0 | hpos
  · subst h0
    obtain ⟨ε, hε⟩ := ReciprocityTheory.PGsh.exists_eps (p := p) C v O hv
    have hs := hodgeTateSetting_ainfTower_of_isPrimitiveRoot p O hv ε hε OE
    obtain ⟨H⟩ := htd_dim_zero p C v O hv OE (show O from (Ainf.ainfTowerL p O hv ε hε).c)
    exact ⟨_, hs, H, 1, Subsingleton.elim _ _, Subsingleton.elim _ _, isUnit_one,
      fun _ => Subsingleton.elim _ _, fun i => (IsEmpty.false i).elim⟩
  · obtain ⟨P', φ, hφ, hL, hg', hact⟩ := GlobalTheory.T.exists_polarisedAbelianScheme_baseChange_ringAction T O io P
    obtain ⟨o', ho'⟩ := hact OE o
    obtain ⟨X', hX', hR⟩ := GlobalTheory.T.nilpotentChart_baseChange_formalGroup T O io P.A P'.A φ hφ g F.F X hX
    obtain ⟨F', hF'⟩ := (GlobalTheory.T.formalGroupLaw_jacobian_extension_changeCoeff T O io).1 g F
    have hX'' : NilChart P'.A F'.F X' := by rw [hF']; exact hX'
    have h := GlobalTheory.T.exists_hodgeTateDatum_formalGroupCharacters p C v O hv T P io P' φ hφ hL hg' (by omega) g (hg'.trans hg) OE o' F' X'
      hX'' (fun a j => MvPowerSeries.map io (α a j))
      (fun a => hR (o.act a) (o'.act a) (α a) (ho' a) (hα a))
    rw [hF'] at h
    exact h
end GlobalTheory.ChF
