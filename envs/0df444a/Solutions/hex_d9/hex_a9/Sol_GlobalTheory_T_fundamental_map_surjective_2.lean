-- Prove2me | solution 2 for GlobalTheory.T.fundamental_map_surjective
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T11:44:21.034799+00:00
-- url     : https://prove2.me/submissions/d7d28a66-ba23-434e-b547-3e419746443b

import Mathlib
import Definitions.hex_cf.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalMapSurjective
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_2a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalMapSurjectiveStatement
import Theorems.hex_e7.hex_9c.Thm_GlobalTheory_MemLoc_FundOnto_fundOnto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (C : Core l), C.FundOnto := by
  first
  | exact GlobalTheory.MemLoc.FundOnto.fundOnto
  | (intros; exact GlobalTheory.MemLoc.FundOnto.fundOnto)
  | (apply GlobalTheory.MemLoc.FundOnto.fundOnto <;> first | assumption | infer_instance)
