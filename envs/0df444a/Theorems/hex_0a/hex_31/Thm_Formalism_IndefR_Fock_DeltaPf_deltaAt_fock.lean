-- Prove2me | Theorems.hex_0a.hex_31.Thm_Formalism_IndefR_Fock_DeltaPf_deltaAt_fock
-- name    : Formalism.IndefR.Fock.DeltaPf.deltaAt_fock
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:30:02.120801+00:00
-- url     : https://prove2.me/theorems/0a314a63-2545-5df6-bb2a-7856497efc01
-- title:
--   Delta Pf: delta At fock
-- statement:
--   The Delta Pf construction uses the delta At fock property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/DeltaPf.lean#L339-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/DeltaPf.lean#L339-L360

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

theorem Formalism.IndefR.Fock.DeltaPf.deltaAt_fock (τ : D.what₂.Tau) (P Q : ℕ) (hm : P + Q ≤ m) (hPn : P ≤ n) (hQn : Q ≤ n) (ap am : ℕ → ℕ) :
    fockF (deltaAt (D := D) (m := m) (n := n) τ P ap Q am) (deltaAt τ P ap Q am) =
        ((Formalism.GradedWeylDivisibility.fockQ (Formalism.GradedWeylDivisibility.hw ℚ le_rfl fun s : Fin P => ap s) (Formalism.GradedWeylDivisibility.hw ℚ le_rfl fun s : Fin P => ap s) :
            ℝ) : ℂ) *
          ((Formalism.GradedWeylDivisibility.fockQ (Formalism.GradedWeylDivisibility.hw ℚ le_rfl fun s : Fin Q => am s)
            (Formalism.GradedWeylDivisibility.hw ℚ le_rfl fun s : Fin Q => am s) : ℝ) : ℂ) ∧
      deltaAt (D := D) (m := m) (n := n) τ P ap Q am ∈ supported ℂ {v : FVar D m n | v.1 = τ} := by sorry
