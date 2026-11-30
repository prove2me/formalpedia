-- Prove2me | solution 1 for CompanionTheory.Groth.AltC.mem_sub_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:42:14.173431+00:00
-- url     : https://prove2.me/submissions/e4750b1a-bb19-4ff5-9bfe-7f90ca7ecec0

import Mathlib
import Definitions.hex_55.hex_cd.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ZelevinskyClassification_ZelevinskyCosets_Imports
import Definitions.hex_c6.hex_f3.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_AltComb
import Theorems.hex_90.hex_c8.Thm_CompanionTheory_Groth_AltC_mem_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Zc.Cos
open CompanionTheory CompanionTheory.Groth CompanionTheory.Groth.AltC
namespace CompanionTheory.Groth.AltC
theorem _root_.solution {α : Type*} {h : ℕ} (W : List α) (c : Fin W.length → Fin h) (p : Fin W.length) :
    W.get p ∈ sub W c (c p) :=
  (mem_sub W c (c p) _).2 ⟨p, rfl, rfl⟩
end CompanionTheory.Groth.AltC
