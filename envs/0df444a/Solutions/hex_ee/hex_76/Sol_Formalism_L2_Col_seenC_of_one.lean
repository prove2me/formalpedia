-- Prove2me | solution 1 for Formalism.L2.Col.seenC_of_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:23:11.202409+00:00
-- url     : https://prove2.me/submissions/448e363d-2f88-4577-834a-77b0f5ca162c

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Theorems.hex_b3.hex_75.Thm_Formalism_L2_Col_embO_of_Kq
import Theorems.hex_6d.hex_28.Thm_Formalism_L2_Col_pullW_mem_vT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X}
namespace Formalism.L2.Col
theorem _root_.solution (hPr : Pr.Ok) {u : Pr.Word} {w : HeightOneSpectrum (𝓞 X.K)} {τ : X.Tau}
    (h : pullW τ w ∈ Pr.vT u) : seenC Pr u w := by
  intro τ'
  rw [embO_of_Kq (hPr.piT_Kq u) τ' τ]
  exact (pullW_mem_vT hPr u τ w).1 h
end Formalism.L2.Col
