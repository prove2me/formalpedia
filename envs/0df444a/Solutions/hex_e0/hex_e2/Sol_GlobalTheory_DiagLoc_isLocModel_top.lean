-- Prove2me | solution 1 for GlobalTheory.DiagLoc.isLocModel_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:35:23.998707+00:00
-- url     : https://prove2.me/submissions/9d17c330-d6a1-4a32-a319-e24514427677

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_bd.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalization
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulKerMemSpanTrBasisDiff
import Definitions.hex_7f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingKrullDimAddEqOfTrBasis
import Definitions.hex_52.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrdegComplexBaseChangeEqStatement
import Definitions.hex_0a.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GraphLocalRingRegularParamsAndDim
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_65.hex_a1.Thm_GlobalTheory_AmpleLocal_frac
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_aa.hex_3a.Thm_GlobalTheory_PairingOfForm_const_mem
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DiagLoc
namespace GlobalTheory.DiagLoc
theorem _root_.solution {K : Type} [Field K] [Algebra ℂ K] [Algebra.EssFiniteType ℂ K] :
    IsLocModel (algebraMap ℂ K) (⊤ : Subring K) where
  const_mem _ := Subring.mem_top _
  isLocalRing := IsLocalRing.of_surjective' (Subring.topEquiv (R := K)).symm.toRingHom
    (Subring.topEquiv (R := K)).symm.surjective
  essFiniteType := by
    letI : Algebra ℂ (⊤ : Subring K) :=
      ((algebraMap ℂ K).codRestrict (⊤ : Subring K) fun _ => Subring.mem_top _).toAlgebra
    show Algebra.EssFiniteType ℂ (⊤ : Subring K)
    exact Algebra.EssFiniteType.of_surjective
      { (Subring.topEquiv (R := K)).symm.toRingHom with commutes' := fun _ => rfl }
      (Subring.topEquiv (R := K)).symm.surjective
  frac f := ⟨f, Subring.mem_top _, 1, Subring.mem_top _, one_ne_zero, mul_one f⟩
end GlobalTheory.DiagLoc
