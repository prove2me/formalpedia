-- Prove2me | Theorems.hex_38.hex_32.Thm_GlobalTheory_JointHarm_MinorBottom_mulSingle_cases
-- name    : GlobalTheory.JointHarm.MinorBottom.mulSingle_cases
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:10:11.262056+00:00
-- url     : https://prove2.me/theorems/383208eb-fce1-5320-9f96-4f7b6238d668
-- title:
--   Minor Bottom: mul Single cases
-- statement:
--   The Minor Bottom construction uses the mul Single cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMinorProductTranslateJointLowestWeight.lean#L230-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMinorProductTranslateJointLowestWeight.lean#L230-L235

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FsubMinorMinus
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
import Definitions.hex_3e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMinorProductTranslateJointLowestWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.JointHarm
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.MinorBottom

theorem GlobalTheory.JointHarm.MinorBottom.mulSingle_cases {ι M : Type} [DecidableEq ι] [One M] (P : ι → M → Prop) (τ : ι) (g : M) (hg : P τ g)
    (h1 : ∀ i, P i 1) (i : ι) : P i ((Pi.mulSingle τ g : ι → M) i) := by sorry
