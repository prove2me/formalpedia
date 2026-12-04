-- Prove2me | solution 1 for GlobalTheory.HTLat.map_span_dlogTv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:46:50.781545+00:00
-- url     : https://prove2.me/submissions/57fee007-7db6-445f-a073-8edd7654eb83

import Mathlib
import Definitions.hex_c2.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StAvDefs
import Definitions.hex_4f.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LogAbsVpOfNormalised
import Definitions.hex_b9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapSmulOfIsHausdorff
import Definitions.hex_ed.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniqueIsAl
import Definitions.hex_74.hex_56.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFiniteFlatTorsionOfIsGt
import Definitions.hex_01.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsGenericPointHom
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteAndFlatTorsion
import Definitions.hex_f6.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLim
import Definitions.hex_91.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCharacterExtAndExistsOfIntegralPoints
import Definitions.hex_89.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsWeilChar
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.EigenSplit GlobalTheory.KernelNoTorsion GlobalTheory.HodgeTateImage
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTLat
attribute [instance] Point.grpG Point.commG Point.grpGt Point.commGt
variable {O : Type} [CommRing O] {G : Over (Sp O)} [GrpObj G] [IsCommMonObj G]
variable {Λ : Type} [CommRing Λ] (α : Out.RingAct G Λ)
variable {p : ℕ} [IsAdicComplete (Ideal.span {(p : O)}) O]
omit [IsCommMonObj G]
namespace GlobalTheory.HTLat
theorem _root_.solution :
    (Submodule.span O (Set.range (dlogTv (G := G) (p := p)))).map (omega G).subtype = htSpan G p := by
  rw [Submodule.map_span]
  unfold htSpan
  congr 1
  ext f
  constructor
  · rintro ⟨_, ⟨χ, rfl⟩, rfl⟩
    exact ⟨(dlogTv χ).2, χ, isAl_dlogTv χ⟩
  · rintro ⟨hf, χ, hχ⟩
    exact ⟨dlogTv χ, ⟨χ, rfl⟩, (congrArg Subtype.val (eq_dlogTv (f := ⟨f, hf⟩) hχ)).symm⟩
end GlobalTheory.HTLat
