-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.Princ.stepX_ok
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:24:22.502487+00:00
-- url     : https://prove2.me/submissions/af87a7a3-b751-40c1-b679-1e3ea25313e4

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_7c.hex_bc.Thm_GlobalTheory_Mem_Col2_stepY_ok
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
open GlobalTheory.Mem.Col2.Princ
variable (X : Fields) (Pr : Primes X) (R : Ranks) (u : Pr.Word)
variable (Jt : ∀ i, (Formalism.L2.Ker.DVar X.Tau (R.N i) (R.N (i + 1)) →₀ ℕ) → ℂ)
variable {X Pr R}
theorem solution (hX : X.Ok) : (stepX X Pr R).Ok := by
  exact stepY_ok _ _ _ _ _ hX (fun _ P => absurd P.2 (Finset.notMem_empty _)) (fun _ P => absurd P.2 (Finset.notMem_empty _))
    fun _ _ => Set.finite_singleton _
