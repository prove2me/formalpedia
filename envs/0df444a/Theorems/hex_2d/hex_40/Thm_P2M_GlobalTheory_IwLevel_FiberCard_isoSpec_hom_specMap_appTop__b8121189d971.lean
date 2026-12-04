-- Prove2me | Theorems.hex_2d.hex_40.Thm_P2M_GlobalTheory_IwLevel_FiberCard_isoSpec_hom_specMap_appTop__b8121189d971
-- name    : P2M_GlobalTheory_IwLevel_FiberCard_isoSpec_hom_specMap_appTop__b8121189d971
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:44:24.790484+00:00
-- url     : https://prove2.me/theorems/2d40d513-35d3-5078-b6cc-ff659867bbea
-- title:
--   P2 M Global Theory Iw Level Fiber Card iso Spec hom spec Map app Top  b8121189d971: P2 M Global Theory Iw Level Fiber Card iso Spec hom spec Map app Top  b8121189d971
-- statement:
--   The P2 M Global Theory Iw Level Fiber Card iso Spec hom spec Map app Top  b8121189d971 construction uses the P2 M Global Theory Iw Level Fiber Card iso Spec hom spec Map app Top  b8121189d971 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsoSpecHomSpecMapAppTop.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsoSpecHomSpecMapAppTop.lean#L15-L18

import Mathlib
import Definitions.hex_43.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RingHomFormallyEtaleOfBijective
import Definitions.hex_b7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsoSpecHomSpecMapAppTop
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
open scoped NumberField
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IwLevel GlobalTheory.IwLevel.FiberCard

theorem P2M_GlobalTheory_IwLevel_FiberCard_isoSpec_hom_specMap_appTop__b8121189d971 {P : Scheme.{0}} [IsAffine P] {R : CommRingCat.{0}} (s : P ⟶ Spec R) :
    P.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ s.appTop) = s := by sorry

alias «GlobalTheory».«IwLevel».«FiberCard».«isoSpec_hom_specMap_appTop'» := P2M_GlobalTheory_IwLevel_FiberCard_isoSpec_hom_specMap_appTop__b8121189d971
