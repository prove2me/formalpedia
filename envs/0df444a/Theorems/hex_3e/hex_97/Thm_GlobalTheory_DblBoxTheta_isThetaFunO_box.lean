-- Prove2me | Theorems.hex_3e.hex_97.Thm_GlobalTheory_DblBoxTheta_isThetaFunO_box
-- name    : GlobalTheory.DblBoxTheta.isThetaFunO_box
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:36:45.337752+00:00
-- url     : https://prove2.me/theorems/3e97ffec-9a63-5bbd-af32-f45287b09f94
-- title:
--   Dbl Box Theta: is Theta Fun O box
-- statement:
--   The Dbl Box Theta construction uses the is Theta Fun O box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsThetaFunDoubledSpaceBoxProduct.lean#L17-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsThetaFunDoubledSpaceBoxProduct.lean#L17-L60

import Mathlib
import Definitions.hex_38.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActOOneOne
import Definitions.hex_54.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaFunDoubledSpaceBoxProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
open Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasMat GlobalTheory.SplitWeil.matrixMeasurableSpace
open GlobalTheory GlobalTheory.DblBoxTheta
open GlobalTheory.DblBox

theorem GlobalTheory.DblBoxTheta.isThetaFunO_box : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (S T : HSp D) (f₁ f₂ : Formalism.IndefR.Datum.WO S T → ℂ),
    Formalism.IndefR.Datum.IsThetaFunO ψ S T f₁ → Formalism.IndefR.Datum.IsThetaFunO ψ S T f₂ →
      Formalism.IndefR.Datum.IsThetaFunO ψ S (GlobalTheory.Doubling.dblSp T) (GlobalTheory.DblBox.box f₁ f₂) := by sorry
