-- Prove2me | Theorems.hex_20.hex_0d.Thm_Formalism_L2_Ker_rf_repsB
-- name    : Formalism.L2.Ker.rf_repsB
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:00:39.30819+00:00
-- url     : https://prove2.me/theorems/200dce65-d55c-5b1e-8583-417b395372d5
-- title:
--   Ker: rf reps B
-- statement:
--   The Ker construction uses the rf reps B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L1311-L1323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L1311-L1323

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.L2.Ker.rf_repsB (H : Sesq V) (hH : IsHerm H) (α : V → ℂ) (A B B₁ Λ : AddSubgroup V) (hB : IsSemiChar H B α) (hΛ : IsSemiChar H Λ α)
    (hB₁ : IsSelfDual H B₁) (h1 : A ⊓ B₁ ≤ Λ) (h2 : B₁ ≤ (A ⊓ B₁) ⊔ (B ⊓ B₁)) (SB : Finset V) (hSB : IsReps Λ B SB) :
    IsReps Λ B₁ (open Classical in SB.filter (· ∈ B₁)) := by sorry
