-- Prove2me | solution 1 for GlobalTheory.PairingFibre.cube_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:10:51.000386+00:00
-- url     : https://prove2.me/submissions/ca42038f-e2b4-4e19-ac84-15d79cdbe323

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_0e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LineBundleIsoDescendsFieldToDedekindDomainStatement
import Definitions.hex_68.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LambdaBundleIsoOfWeilPairingCompatible
import Definitions.hex_53.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilPairingEqOfIsomorphicCubePairingsStatement
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfInvariant
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_ed.hex_22.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LbIsoLinComb
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_d0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRing
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_8d.hex_80.Thm_GlobalTheory_PolBaseChange_lbIso_refl
import Theorems.hex_96.hex_f1.Thm_GlobalTheory_PowPrimitive_lbIso_linComb
import Theorems.hex_6c.hex_b3.Thm_GlobalTheory_lbIso_refl
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.PairingFibre
variable {S S' : Scheme.{0}} {s : S' ⟶ S}
namespace GlobalTheory.PairingFibre
theorem _root_.solution {G : Over S} {G' : Over S'} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
    {φ : G'.left ⟶ G.left} (h : IsGrpPullback G' G s φ) {L : LB G.left} {L' : LB G'.left} (hL : L.IsLB)
    (hL' : L'.IsLB) (w : LBIso L' (L.pull φ)) {T : Over S} {T' : Over S'} (U : T'.left ⟶ T.left)
    (hU : U ≫ T.hom = T'.hom ≫ s) {n : ℕ} (x' : Fin n → (T' ⟶ G')) (x : Fin n → (T ⟶ G))
    (hx : ∀ i, (x' i).left ≫ φ = U ≫ (x i).left) : LBIso (cubeLB G' x' L') ((cubeLB G x L).pull U) := by
  have hc : (cubeLB G x L).IsLB := DVR.linComb_isLB L hL _ _
  refine LBIso.trans (B := cubeLB G' x' (L.pull φ)) (DVR.linComb_isLB L' hL' _ _)
    (DVR.linComb_isLB _ (Geo.Tor.pull_isLB hL φ) _ _) (Geo.Tor.pull_isLB hc U) (PowPrimitive.lbIso_linComb w _ _) ?_
  exact LBIso.chartPull (Geo.Tor.chartPullLinComb L φ _ _ _ U fun I =>
    Geo.Tor.psum_push h x' x (Over.homMk U hU) (fun i => Over.OverMorphism.ext (hx i)) I.down)
    (Geo.Tor.chartPullPull _ U U rfl) (PolBaseChange.lbIso_refl hc)
end GlobalTheory.PairingFibre
