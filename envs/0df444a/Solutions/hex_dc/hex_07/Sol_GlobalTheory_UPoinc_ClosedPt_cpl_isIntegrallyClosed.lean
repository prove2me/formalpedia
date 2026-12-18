-- Prove2me | solution 1 for GlobalTheory.UPoinc.ClosedPt.cpl_isIntegrallyClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T03:14:49.744794+00:00
-- url     : https://prove2.me/submissions/d58c1c9d-dacf-4bb3-b9d0-3b25e805e9fb

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_99.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EssFiniteTypeIntStalk
import Definitions.hex_93.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndCharExistsOfIsMonHom
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterGroupFinrankLeMinSignatureUnitaryTrait
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_34.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMinimalPsiCoordinateAssociatedFourierPowerStatement
import Definitions.hex_18.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegerActionSemiAbelianAlongTraitsOpenStatement
import Definitions.hex_9f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryTraitCentredClosedPointStatement
import Definitions.hex_c7.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformiserOrderEqOfAssociatedStalkImageStatement
import Definitions.hex_70.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BalancedPosDefFiniteProjectiveLatticeStatement
import Definitions.hex_3e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitLatticeMapAtClosedPointStatement
import Definitions.hex_88.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompletedLocalRingEndomorphismCharacterActStatement
import Definitions.hex_12.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalHomCompletedStalkToDvrOverTraitStatement
import Definitions.hex_3c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBalancedLatticeDataClosedPoint
import Theorems.hex_34.hex_af.Thm_GlobalTheory_AddLaw_Represents_of_equiv
import Theorems.hex_e4.hex_b1.Thm_GlobalTheory_AnalyticNormality_completion_isDomain_and_isIntegrallyClosed
import Theorems.hex_99.hex_5e.Thm_GlobalTheory_ArcConst_isDomain
import Theorems.hex_b6.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_Fan_CMOrd_of_equiv
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_65.hex_5d.Thm_GlobalTheory_GenFan_essFiniteType_int_stalk
import Theorems.hex_4b.hex_ec.Thm_GlobalTheory_Poinc_CompletedStalk_essFiniteType_int_stalk
import Theorems.hex_af.hex_65.Thm_GlobalTheory_PolFan_IsPolFanOn_of_equiv
import Theorems.hex_da.hex_95.Thm_GlobalTheory_SectionRing_isDomain
import Theorems.hex_2a.hex_07.Thm_GlobalTheory_TorsorUnit_IsTorsorOn_of_equiv
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_bf.hex_24.Thm_GlobalTheory_WeilDeligne_IsPurePair_of_equiv
import Theorems.hex_ce.hex_62.Thm_GlobalTheory_ZH_ArithBase_isDomain
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_4f.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_isDomain
import Theorems.hex_77.hex_2a.Thm_ReciprocityTheory_PGsh_Up_FrobeniusGroupField_isDomain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open GlobalTheory
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.ClosedPt
namespace GlobalTheory.UPoinc.ClosedPt
theorem _root_.solution : ∀ (o' Ω : Type) [CommRing o'] [Field Ω] [Algebra o' Ω] [ArithBase o' Ω] (M : RatModel o' Ω) (x : M.Z), IsIntegrallyClosed (M.Z.presheaf.stalk x) → ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (j : M.Z.presheaf.stalk x →+* R), IsCpl j → IsIntegrallyClosed R := by
  intro o' Ω _ _ _ hA M x hic R _ _ _ j hC
  obtain ⟨e, -⟩ := hC
  have hinjΩ := M.stalkHom_injective x
  haveI : IsDomain (M.Z.presheaf.stalk x) := hinjΩ.isDomain
  haveI : CharZero Ω := hA.char
  haveI : CharZero (M.Z.presheaf.stalk x) := (RingHom.charZero_iff hinjΩ).2 inferInstance
  haveI := hic
  haveI : Algebra.EssFiniteType ℤ (M.Z.presheaf.stalk x) := GlobalTheory.Poinc.CompletedStalk.essFiniteType_int_stalk M x
  obtain ⟨hRd, hRi⟩ := GlobalTheory.AnalyticNormality.completion_isDomain_and_isIntegrallyClosed (M.Z.presheaf.stalk x)
  exact IsIntegrallyClosed.of_equiv e
end GlobalTheory.UPoinc.ClosedPt
