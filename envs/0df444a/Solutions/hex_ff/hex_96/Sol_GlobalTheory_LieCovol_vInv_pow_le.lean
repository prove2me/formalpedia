-- Prove2me | solution 1 for GlobalTheory.LieCovol.vInv_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:22:34.917255+00:00
-- url     : https://prove2.me/submissions/c3da6a3e-8b9c-478e-a3ac-6907d428de4d

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_72.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentLieLatticeDomainVolumeBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV MeasureTheory
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.LieCovol
namespace GlobalTheory.LieCovol
theorem _root_.solution (K : Type) [Field K] [NumberField K] :
    Formalism.HermitianLatticesTheory.vInv K ^ Formalism.HermitianLatticesTheory.fDeg K ≤ |(discr K : ℝ)| ^ (1 / 2 : ℝ) := by
  have hf : 0 < Formalism.HermitianLatticesTheory.fDeg K := Fintype.card_pos
  have ha : 0 ≤ |(discr K : ℝ)| := abs_nonneg _
  have hroot : (|(discr K : ℝ)| ^ ((1 : ℝ) / (2 * Formalism.HermitianLatticesTheory.fDeg K))) ^ Formalism.HermitianLatticesTheory.fDeg K = |(discr K : ℝ)| ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
    congr 1
    have : (Formalism.HermitianLatticesTheory.fDeg K : ℝ) ≠ 0 := by exact_mod_cast hf.ne'
    field_simp
  unfold Formalism.HermitianLatticesTheory.vInv
  rw [div_pow, hroot]
  exact div_le_self (Real.rpow_nonneg ha _) (one_le_pow₀ (by norm_num))
end GlobalTheory.LieCovol
