-- Prove2me | solution 1 for Formalism.L2.Col.pullW_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:46:23.218268+00:00
-- url     : https://prove2.me/submissions/d47972d9-b773-4010-8313-24e414652e70

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Theorems.hex_21.hex_46.Thm_Formalism_L2_Col_eq_of_pullW_eq
import Theorems.hex_88.hex_08.Thm_Formalism_L2_Col_owedS_inj_Pbar
import Theorems.hex_6d.hex_28.Thm_Formalism_L2_Col_pullW_mem_vT
import Theorems.hex_af.hex_31.Thm_Formalism_L2_Col_seenC_or_seenBarC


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
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K))
    (hw : (Pr.T u : 𝓞 X.K) ∈ w.asIdeal) : Function.Injective fun τ : X.Tau => pullW τ w := by
  intro τ τ' h
  rcases seenC_or_seenBarC hX hPr u w hw with hs | hs
  · exact eq_of_pullW_eq hX hPr u w h ((pullW_mem_vT hPr u τ w).2 (hs τ))
  · exact owedS_inj_Pbar hX hPr u w h ((conjP_pullW_mem_vT_iff hPr u τ w).2 (hs τ))
end Formalism.L2.Col
