-- Prove2me | Theorems.hex_0b.hex_1b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothLin_hasDerivAt_exp_entries_58c72d020def
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothLin_hasDerivAt_exp_entries_58c72d020def
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:04:49.377166+00:00
-- url     : https://prove2.me/theorems/0b1b51f6-9c6b-53cf-9bea-2ff9f71d7867
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Lin has Deriv At exp entries 58c72d020def: P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Lin has Deriv At exp entries 58c72d020d
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Lin has Deriv At exp entries 58c72d020def construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Lin has Deriv At exp entries 58c72d020def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionAdditive.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionAdditive.lean#L14-L25

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_49.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraOfLinearGroupClosedStatement
import Definitions.hex_fa.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionAdditive
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.SmoothLin
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothLin_hasDerivAt_exp_entries_58c72d020def (X : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ => (Matrix.of.symm (NormedSpace.exp (t • X)) : Fin n → Fin n → ℂ))
      (Matrix.of.symm X) 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«SmoothLin».«hasDerivAt_exp_entries» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothLin_hasDerivAt_exp_entries_58c72d020def
