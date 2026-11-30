-- Prove2me | Theorems.hex_3f.hex_8b.Thm_GlobalTheory_FlagUnit_gramIn_invariant
-- name    : GlobalTheory.FlagUnit.gramIn_invariant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:21:27.264171+00:00
-- url     : https://prove2.me/theorems/3f8b0966-15bb-526d-a08e-69909057faf2
-- title:
--   Flag Unit: gram In invariant
-- statement:
--   The Flag Unit construction uses the gram In invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryLiftedFlagBasisReduceModLevel.lean#L20-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryLiftedFlagBasisReduceModLevel.lean#L20-L35

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_fa.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryLiftedFlagBasisReduceModLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FlagUnit

theorem GlobalTheory.FlagUnit.gramIn_invariant (I : AutInst) (β : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) (x : I.Gf)
    (M : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F))
    (hM : I.fmat x * (β : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) = (β : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) * M) :
    Formalism.UG.cT (sigA I) M * gramIn I β * M = gramIn I β := by sorry
