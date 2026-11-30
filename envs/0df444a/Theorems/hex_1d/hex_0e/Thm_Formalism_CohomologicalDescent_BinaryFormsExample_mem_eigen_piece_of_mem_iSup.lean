-- Prove2me | Theorems.hex_1d.hex_0e.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_mem_eigen_piece_of_mem_iSup
-- name    : Formalism.CohomologicalDescent.BinaryFormsExample.mem_eigen_piece_of_mem_iSup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:30:32.939952+00:00
-- url     : https://prove2.me/theorems/1d0eed56-89eb-4eb2-bc15-62f5355c0518
-- title:
--   Binary Forms Example: mem eigen piece of mem i Sup
-- statement:
--   The Binary Forms Example construction uses the mem eigen piece of mem i Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L415-L433
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L415-L433

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization

theorem Formalism.CohomologicalDescent.BinaryFormsExample.mem_eigen_piece_of_mem_iSup {O K V : Type*} [CommRing O] [Field K] [Algebra O K] [AddCommGroup V] [Module K V] [Module O V]
    [IsScalarTower O K V] (f : Module.End K V) (μ : ℕ → K) (hμ : Function.Injective μ) (N : ℕ → Submodule O V)
    (hN : ∀ n', ∀ x ∈ N n', x ∈ f.eigenspace (μ n')) (n : ℕ) (x : V) (hx : x ∈ ⨆ n', N n')
    (hxe : x ∈ f.eigenspace (μ n)) : x ∈ N n := by sorry
