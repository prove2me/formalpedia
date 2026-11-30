-- Prove2me | Theorems.hex_34.hex_c5.Thm_GlobalTheory_SnMass_VolN_CovH_mv_mulVec
-- name    : GlobalTheory.SnMass.VolN.CovH.mv_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:01:41.484269+00:00
-- url     : https://prove2.me/theorems/34c559fc-a6e5-5f19-8eb4-e8c74bfd1a13
-- title:
--   Cov H: mv mul Vec
-- statement:
--   The Cov H construction uses the mv mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeMiddleLatticeHomLatticeIdeal.lean#L359-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeMiddleLatticeHomLatticeIdeal.lean#L359-L362

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_ce.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentMiddleRowMemHomLattice
import Definitions.hex_db.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeInverseDifferentPowMulLattice
import Definitions.hex_4c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeMiddleLatticeHomLatticeIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.CovH
open GlobalTheory.HomCovolume GlobalTheory.SnMass.FrameDual GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
variable {E : Type} [Field E] {n : ℕ}
variable {k r : ℕ} (σ : E →+* E) (J : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) E) (φ : E →+* ℂ)
  (B : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)

theorem GlobalTheory.SnMass.VolN.CovH.mv_mulVec {m : ℕ} (Y : Matrix (Fin (2 * r + k + 1)) (Fin m) E) (u : Fin m → E) :
    mv φ (Y *ᵥ u) = Y.map φ *ᵥ fun j => φ (u j) := by sorry
