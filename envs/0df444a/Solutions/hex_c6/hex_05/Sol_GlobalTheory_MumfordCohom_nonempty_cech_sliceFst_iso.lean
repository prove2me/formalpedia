-- Prove2me | solution 1 for GlobalTheory.MumfordCohom.nonempty_cech_sliceFst_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:50:24.832155+00:00
-- url     : https://prove2.me/submissions/0669feab-22bc-4a2b-b4a8-3005de2dfc77

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_7f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RingKrullDimLeOfQuasiFinite
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_5c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_TrdegEqOfLocallyIsStandardSmoothOfRelativeDimens
import Definitions.hex_22.hex_da.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianProjectiveBaseChange
import Definitions.hex_db.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBPullIsoOfIsOpenImmersion
import Definitions.hex_d0.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsAffineOpenBiInfOfLe
import Definitions.hex_ff.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SubsingletonOfPoints
import Definitions.hex_20.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinrankMumfordBundleCechHomologyOriginStatement
import Definitions.hex_42.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MumfordBundleCechCohomologyFinrank
import Theorems.hex_95.hex_90.Thm_GlobalTheory_AbLaw_SecOnR_restrict_bijective
import Theorems.hex_1c.hex_62.Thm_GlobalTheory_AbLaw_SecOn_restrict_bijective
import Theorems.hex_22.hex_78.Thm_GlobalTheory_isIso_cechComplexMap
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.MumfordCohom
namespace GlobalTheory.MumfordCohom
theorem _root_.solution {R : Type} [CommRing R] {Y : Scheme.{0}}
    (f : Y ⟶ Spec (CommRingCat.of R)) (M : LB Y) {κ₁ κ₂ : Type} [LinearOrder κ₁] [LinearOrder κ₂]
    (U : κ₁ → Y.Opens) (W : κ₂ → Y.Opens) (T : Finset κ₂) (O : Y.Opens) (hO : O = ⨅ j ∈ T, W j) :
    Nonempty (cechLB f M (fun i => U i ⊓ O) ≅ cechComplex (Cube.sliceFst
      (secCube f M fun u : κ₁ ⊕ₗ κ₂ => Sum.elim U W (ofLex u)) T)) := by
  subst hO
  have h₁ (s : Finset κ₁) : ⨅ u ∈ Cube.sumVertex s T, Sum.elim U W (ofLex u) ≤
      ⨅ i ∈ s, (U i ⊓ ⨅ j ∈ T, W j) :=
    le_iInf₂ fun i hi => le_inf
      (biInf_le (fun u : κ₁ ⊕ₗ κ₂ => Sum.elim U W (ofLex u)) (Cube.inl_mem_sumVertex.2 hi))
      (le_iInf₂ fun j hj =>
        biInf_le (fun u : κ₁ ⊕ₗ κ₂ => Sum.elim U W (ofLex u)) (Cube.inr_mem_sumVertex.2 hj))
  have h₂ (s : Finset κ₁) (hs : s.Nonempty) : ⨅ i ∈ s, (U i ⊓ ⨅ j ∈ T, W j) ≤
      ⨅ u ∈ Cube.sumVertex s T, Sum.elim U W (ofLex u) := by
    refine le_iInf₂ fun u hu => ?_
    rcases u with i | j
    · exact (biInf_le (fun i => U i ⊓ ⨅ j ∈ T, W j) (Cube.inl_mem_sumVertex.1 hu)).trans inf_le_left
    · obtain ⟨i, hi⟩ := hs
      exact (biInf_le (fun i => U i ⊓ ⨅ j ∈ T, W j) hi).trans
        (inf_le_right.trans (biInf_le W (Cube.inr_mem_sumVertex.1 hu)))
  let φ : secCube f M (fun i => U i ⊓ ⨅ j ∈ T, W j) ⟶ Cube.sliceFst
      (secCube f M fun u : κ₁ ⊕ₗ κ₂ => Sum.elim U W (ofLex u)) T :=
    Cube.homMk (fun s => SecOnR.restrict f M (h₁ s)) fun {s t} _ x =>
      (SecOnR.restrict_restrict f _ (h₁ t) x).trans (SecOnR.restrict_restrict f (h₁ s) _ x).symm
  exact ⟨@asIso _ _ _ _ (cechComplexMap φ) (isIso_cechComplexMap φ fun s hs =>
    SecOnR.restrict_bijective f (h₁ s) (h₂ s hs))⟩
end GlobalTheory.MumfordCohom
