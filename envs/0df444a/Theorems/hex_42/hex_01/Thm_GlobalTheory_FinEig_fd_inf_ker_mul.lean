-- Prove2me | Theorems.hex_42.hex_01.Thm_GlobalTheory_FinEig_fd_inf_ker_mul
-- name    : GlobalTheory.FinEig.fd_inf_ker_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:09:09.668487+00:00
-- url     : https://prove2.me/theorems/420109a8-6442-5912-a71a-e3c26616e98a
-- title:
--   Fin Eig: fd inf ker mul
-- statement:
--   The Fin Eig construction uses the fd inf ker mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalOfCommutingFiniteAlgebraJointEi.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalOfCommutingFiniteAlgebraJointEi.lean#L10-L23

import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_46.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfCommutingFiniteAlgebraJointEi
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.FinEig
open Polynomial
variable {M : Type} [AddCommGroup M] [Module ℂ M]

theorem GlobalTheory.FinEig.fd_inf_ker_mul (N : Submodule ℂ M) (f g : Module.End ℂ M) (hf : ∀ v ∈ N, f v ∈ N)
    (h1 : FiniteDimensional ℂ ↥(N ⊓ LinearMap.ker f)) (h2 : FiniteDimensional ℂ ↥(N ⊓ LinearMap.ker g)) :
    FiniteDimensional ℂ ↥(N ⊓ LinearMap.ker (g * f)) := by sorry
