-- Prove2me | Theorems.hex_38.hex_67.Thm_GlobalTheory_MiTop_FirstVec_exists_elem
-- name    : GlobalTheory.MiTop.FirstVec.exists_elem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T20:54:15.410005+00:00
-- url     : https://prove2.me/theorems/3867358e-7ddb-5212-b4ee-69d81103ae2f
-- title:
--   First Vec: exists elem
-- statement:
--   The First Vec construction uses the exists elem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulVecSingleAt.lean#L157-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulVecSingleAt.lean#L157-L165

import Mathlib
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_f9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulVecSingleAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MiTop GlobalTheory.MiTop.FirstVec
variable {D : D7} {S S₀ S₁ : HSp D} {ρ : ℕ} {ψ : AddChar (AF D.host.F) ℂ}

theorem GlobalTheory.MiTop.FirstVec.exists_elem (d : HypDec S S₀ ρ) (y : Fin S₀.rank → AE D) {i j : Fin ρ} (hij : i < j) (s : AE D) :
    ∃ n ∈ flagN d, mt S n ⬝ d.jX = d.jX ⬝ (1 + Matrix.single i j s) ∧ mt S n *ᵥ (d.j0 *ᵥ y) = d.j0 *ᵥ y := by sorry
