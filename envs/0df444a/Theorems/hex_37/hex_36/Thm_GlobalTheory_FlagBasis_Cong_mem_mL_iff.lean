-- Prove2me | Theorems.hex_37.hex_36.Thm_GlobalTheory_FlagBasis_Cong_mem_mL_iff
-- name    : GlobalTheory.FlagBasis.Cong.mem_mL_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:16:55.070927+00:00
-- url     : https://prove2.me/theorems/3736c6db-7db3-5edb-8dc2-83ec47fc1b01
-- title:
--   Cong: mem m L iff
-- statement:
--   The Cong construction uses the mem m L iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LevelCongruenceIffFlagConditions.lean#L106-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LevelCongruenceIffFlagConditions.lean#L106-L139

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_30.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelCongruenceIffFlagConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
open GlobalTheory GlobalTheory.FlagBasis GlobalTheory.FlagBasis.Cong

theorem GlobalTheory.FlagBasis.Cong.mem_mL_iff (I : AutInst) (g : ℕ) (β : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) (hβ : IsFrame β I.L) (y : VA I) :
    y ∈ mL I g ↔ ∀ i, ∃ t ∈ IntAf I.F I.E,
      (((β⁻¹ : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) *ᵥ y) i =
        (g : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F) * t := by sorry
