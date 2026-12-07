-- Prove2me | Theorems.hex_1c.hex_7b.Thm_GlobalTheory_MiTop_FirstVec_flag_act
-- name    : GlobalTheory.MiTop.FirstVec.flag_act
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T20:55:12.702095+00:00
-- url     : https://prove2.me/theorems/1c7b1872-a7f3-5374-8ac9-2b7363a08909
-- title:
--   First Vec: flag act
-- statement:
--   The First Vec construction uses the flag act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulVecSingleAt.lean#L131-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulVecSingleAt.lean#L131-L141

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

theorem GlobalTheory.MiTop.FirstVec.flag_act (d : HypDec S S₀ ρ) (y : Fin S₀.rank → AE D) {n : GA D S} (hn : n ∈ flagN d) :
    (∀ p q : Fin ρ, q ≤ p → (d.pX ⬝ (mt S n ⬝ d.jX)) p q = (1 : Mx D ρ ρ) p q) ∧
      ∃ β, mt S n *ᵥ (d.j0 *ᵥ y) = d.j0 *ᵥ y + d.jX *ᵥ β := by sorry
