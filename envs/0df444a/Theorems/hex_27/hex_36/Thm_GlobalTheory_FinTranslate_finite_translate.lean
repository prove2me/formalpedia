-- Prove2me | Theorems.hex_27.hex_36.Thm_GlobalTheory_FinTranslate_finite_translate
-- name    : GlobalTheory.FinTranslate.finite_translate
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:53:50.977206+00:00
-- url     : https://prove2.me/theorems/2736a1cc-c7a0-58a3-a292-9bac44d7b6f7
-- title:
--   Fin Translate: finite translate
-- statement:
--   The Fin Translate construction uses the finite translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/SmulEqZeroOfInf.lean#L272-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/SmulEqZeroOfInf.lean#L272-L284

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinTranslate
open GlobalTheory.DualPairCheck
variable {D : D7}
variable (S T : HSp D)
variable {S T}
variable (S T)
variable (ψ : AddChar (AF D.host.F) ℂ)
variable {S T ψ}

theorem GlobalTheory.FinTranslate.finite_translate : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D), IsStdChar D ψ (-1) → IsInfFam θ → ∀ f, IsThetaFunO ψ S T f → (∀ (γ : Matrix (Fin T.rank) (Fin S.rank) D.host.E) (u v : WO S T), u.map (infPart D) = 0 → v.map (finPart D) = 0 → ratW T S γ = u + v → heisO ψ S T u f 0 = heisO ψ S T (-v) f 0) ∧ ∀ (u : WO S T), u.map (infPart D) = 0 → IsThetaFunO ψ S T (heisO ψ S T u f) ∧ ∀ (sS BS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT BT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ) (P : MvPolynomial (FVar D T.rank S.rank) ℂ), pureTensorO ψ θ S T sS sT BS BT (heisO ψ S T u f) P = heisO ψ S T u (pureTensorO ψ θ S T sS sT BS BT f P) := by sorry
