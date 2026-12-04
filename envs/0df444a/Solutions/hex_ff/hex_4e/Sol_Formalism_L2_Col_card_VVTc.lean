-- Prove2me | solution 1 for Formalism.L2.Col.card_VVTc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:54:25.737679+00:00
-- url     : https://prove2.me/submissions/11395e6d-ef1e-4c4c-8f58-e3b920219850

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Theorems.hex_d6.hex_dd.Thm_Formalism_L2_Col_pullW_injective
import Theorems.hex_f3.hex_87.Thm_Formalism_L2_Col_seenC_T_mem
import Theorems.hex_8c.hex_18.Thm_Formalism_L2_Col_seenBarC_T_mem
import Theorems.hex_ee.hex_76.Thm_Formalism_L2_Col_seenC_of_one
import Theorems.hex_f8.hex_d5.Thm_Formalism_L2_Col_T_mem
import Theorems.hex_2e.hex_06.Thm_Formalism_L2_Col_mem_VVTc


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
variable [Nonempty X.Tau]
variable {R : Ranks} (W : Wts X Pr.Word R)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K)) :
    (VVTc W u w).card = (topsP W u w).card := by
  classical
  have hmem : ∀ τ ∈ topsP W u w, pullW τ w ∈ Pr.vT u := fun τ hτ => (Finset.mem_filter.1 hτ).2
  symm
  refine Finset.card_bij (fun τ hτ => (⟨pullW τ w, hmem τ hτ⟩ : {P // P ∈ Pr.vT u})) ?_ ?_ ?_
  · intro τ hτ
    exact (mem_VVTc W u w _).2 ⟨τ, hτ, rfl⟩
  · intro τ hτ τ' _ e
    exact pullW_injective hX hPr u w ((seenC_of_one hPr (hmem τ hτ)).T_mem hX hPr) (congrArg Subtype.val e)
  · intro P hP
    obtain ⟨τ, hτ, e⟩ := (mem_VVTc W u w P).1 hP
    exact ⟨τ, hτ, Subtype.ext e⟩
end Formalism.L2.Col
