-- Prove2me | Theorems.hex_08.hex_ff.Thm_GlobalTheory_UPel_HT_Hecke_Comp_lift_id_one_grpSchemeSquareProductMap
-- name    : GlobalTheory.UPel.HT.Hecke.Comp.lift_id_one_grpSchemeSquareProductMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:36:28.762869+00:00
-- url     : https://prove2.me/theorems/08ff8cdd-1eaa-5709-bd96-6a1d6d6f489b
-- title:
--   Comp: lift id one grp Scheme Square Product Map
-- statement:
--   The Comp construction uses the lift id one grp Scheme Square Product Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorInverseHeckeTranslatesForgetLevel.lean#L106-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorInverseHeckeTranslatesForgetLevel.lean#L106-L110

import Mathlib
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeckeMap
import Definitions.hex_91.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentHomQuotientGaloisGroupScheme
import Definitions.hex_aa.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackProdInjectiveBirigidifiedGaloisIsogenyStatement
import Definitions.hex_15.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianSchemeIdPowFiniteEtaleSurjective
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_e0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeSubFiniteFree
import Definitions.hex_c7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricFibreMulKTorsorHarrisTaylorStatement
import Definitions.hex_dc.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BirigidifiedPullbackMulPairIsoTensorPowSqStatement
import Definitions.hex_e9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorInverseHeckeTranslatesForgetLevel
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.Hecke.Comp
variable {S : Scheme.{0}}

theorem GlobalTheory.UPel.HT.Hecke.Comp.lift_id_one_grpSchemeSquareProductMap {A B : Over S} [GrpObj A] [IsCommMonObj A] [GrpObj B] [IsCommMonObj B] (f : A ⟶ B)
    [IsMonHom f] : (lift (𝟙 A) (1 : A ⟶ A)).left ≫ GlobalTheory.UPel.HT.Hecke.sq2 f = f.left ≫ (lift (𝟙 B) (1 : B ⟶ B)).left := by sorry
