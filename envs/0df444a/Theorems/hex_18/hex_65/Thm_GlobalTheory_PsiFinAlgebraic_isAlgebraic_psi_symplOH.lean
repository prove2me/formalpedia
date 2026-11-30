-- Prove2me | Theorems.hex_18.hex_65.Thm_GlobalTheory_PsiFinAlgebraic_isAlgebraic_psi_symplOH
-- name    : GlobalTheory.PsiFinAlgebraic.isAlgebraic_psi_symplOH
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:57:10.538125+00:00
-- url     : https://prove2.me/theorems/18658e3e-39fa-5523-8e59-603d9bc8c6ff
-- title:
--   Psi Fin Algebraic: is Algebraic psi sympl OH
-- statement:
--   The Psi Fin Algebraic construction uses the is Algebraic psi sympl OH property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsAlgebraicStdCharHalfSymplecticRealPartZero.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsAlgebraicStdCharHalfSymplecticRealPartZero.lean#L29-L35

import Mathlib
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IdempotentAdelesAndSmallAdelicMatrices
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsAlgebraicStdCharHalfSymplecticRealPartZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PsiFinAlgebraic

theorem GlobalTheory.PsiFinAlgebraic.isAlgebraic_psi_symplOH : ∀ {D : D7} {ψ : AddChar (AF D.host.F) ℂ}, IsStdChar D ψ (-1) → ∀ (S T : HSp D) (u v : WO S T),
    u.map (infPart D) = 0 → v.map (infPart D) = 0 → IsAlgebraic ℚ (ψ (symplOH S T u v)) := by sorry
