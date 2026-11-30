-- Prove2me | Theorems.hex_26.hex_fb.Thm_Formalism_IndefR_Fock_DeltaPf_psiM_mem
-- name    : Formalism.IndefR.Fock.DeltaPf.psiM_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:39:37.125699+00:00
-- url     : https://prove2.me/theorems/26fb43c2-8132-4f29-a21f-44e6611571a4
-- title:
--   Delta Pf: psi M mem
-- statement:
--   The Delta Pf construction uses the psi M mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/DeltaPf.lean#L331-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/DeltaPf.lean#L331-L337

import Definitions.hex_57.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_SquareNormIntegralNonneg
import Definitions.hex_f7.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HookBound
import Definitions.hex_2d.hex_4c.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_DeltaPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DeltaPf
open Formalism.REAL
variable {D : D7} {m n : ℕ}

theorem Formalism.IndefR.Fock.DeltaPf.psiM_mem (τ : D.what₂.Tau) (P : ℕ) {Q : ℕ} (hm : P + Q ≤ m) (hn : Q ≤ n)
    (x : MvPolynomial (Fin Q × Fin Q) ℚ) :
    psiM τ P hm hn x ∈ supported ℂ {v : FVar D m n | v.1 = τ ∧ P ≤ (v.2.1 : ℕ)} := by sorry
