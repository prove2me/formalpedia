-- Prove2me | Theorems.hex_0a.hex_2c.Thm_GlobalTheory_DownLift_liftRows_injective_and_typeProperties_of_nonvanishing
-- name    : GlobalTheory.DownLift.liftRows_injective_and_typeProperties_of_nonvanishing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:57:07.448974+00:00
-- url     : https://prove2.me/theorems/0a2cad70-a7b6-5747-98f9-8c3bf00d8d61
-- title:
--   Down Lift: lift Rows injective and type Properties of nonvanishing
-- statement:
--   The Down Lift construction uses the lift Rows injective and type Properties of nonvanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LiftRowsInjectiveAndTypePropertiesOfNonvanishing.lean#L30-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LiftRowsInjectiveAndTypePropertiesOfNonvanishing.lean#L30-L54

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_50.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ParamsEx
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_94.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InnerPosOfInnerNe
import Definitions.hex_7b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DownwardThetaLiftEigenformIsEigenform
import Definitions.hex_9c.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftGenerationFinitePlaces
import Definitions.hex_02.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftGenerationAtRealPlaces
import Definitions.hex_da.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DownwardThetaLiftPreservesGood
import Definitions.hex_e1.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodTypesExcludeLevelCharacter
import Definitions.hex_89.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasStringOfLift
import Definitions.hex_dc.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsParamDefinite
import Definitions.hex_38.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdjointComp
import Definitions.hex_07.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeNZOfNonVanGen
import Definitions.hex_3f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegrableContAut
import Definitions.hex_48.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeOfMemPartW
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_8a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftRowsInjectiveAndTypePropertiesOfNonvanishing
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory GlobalTheory.DownLift

theorem GlobalTheory.DownLift.liftRows_injective_and_typeProperties_of_nonvanishing : GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Hk3.HoweUnram → ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), GlobalTheory.LiftRows.Given R F → R.FullP → GlobalTheory.RawLift.RallisConv D → (∀ i t, NonVan R i t) → GlobalTheory.LiftRows.LiftInj R ∧ ∀ i t, TypeNZ R i t ∧ GoodMem R i t ∧ DownEig R i t ∧ UnrCorr R i t (fun _ => True) ∧ Saturated R i t := by sorry
