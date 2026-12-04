-- Prove2me | Theorems.hex_01.hex_7c.Thm_Formalism_IndefR_Eqv_shifted_bound
-- name    : Formalism.IndefR.Eqv.shifted_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:12:54.917481+00:00
-- url     : https://prove2.me/theorems/017cba40-6683-5f2d-8111-d72bc253088a
-- title:
--   Eqv: shifted bound
-- statement:
--   The Eqv construction uses the shifted bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ShiftedBound.lean#L15-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ShiftedBound.lean#L15-L97

import Definitions.hex_c0.hex_82.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MdTendstoSeq
import Definitions.hex_e2.hex_3c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ShiftedBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Filter Topology
open scoped TensorProduct ContDiff ENNReal
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D} {k : ℕ}

theorem Formalism.IndefR.Eqv.shifted_bound {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {f : WO S T → ℂ}
    (hf : IsThetaFunO ψ S T f) {M : (Fin k → ℝ) →+ WO S T} {P : WO S T →+ (Fin k → ℝ)} (hM : IsRealFrame M)
    (hPc : Continuous P) (hMP : ∀ w, M (P w) = eInf D • w) (n : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ B, ∀ y t, ‖t‖ ≤ R → ‖iteratedFDeriv ℝ n (Gf ψ M f y) t‖ ≤ B := by sorry
