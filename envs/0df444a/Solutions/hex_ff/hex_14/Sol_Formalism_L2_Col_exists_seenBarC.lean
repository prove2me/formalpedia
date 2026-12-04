-- Prove2me | solution 1 for Formalism.L2.Col.exists_seenBarC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:40:21.375887+00:00
-- url     : https://prove2.me/submissions/190b949a-a018-4a53-99a4-609a54e62ee9

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Theorems.hex_33.hex_f4.Thm_Formalism_L2_Col_Fields_Ok_nonempty_Tau
import Theorems.hex_38.hex_f0.Thm_Formalism_L2_Col_owedS_exists_prime
import Theorems.hex_15.hex_4c.Thm_Formalism_L2_Col_Fields_Ok_f_pos
import Theorems.hex_1b.hex_69.Thm_Formalism_L2_Col_Primes_Ok_piT_ne_zero
import Theorems.hex_b8.hex_62.Thm_Formalism_L2_Col_conjO_mem_Kq
import Theorems.hex_b3.hex_75.Thm_Formalism_L2_Col_embO_of_Kq
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs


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
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) : ∃ w : HeightOneSpectrum (𝓞 X.K), seenBarC Pr u w := by
  obtain ⟨τ⟩ := hX.nonempty_Tau
  obtain ⟨P, hP⟩ : (Pr.vT u).Nonempty := by
    rw [← Finset.card_pos, hPr.vT_card u]
    exact hX.f_pos
  have hmem : Pr.piT u ∈ P.asIdeal := (mem_divs (hPr.piT_ne_zero u) P).1 hP
  have hmem' : X.conjO (Pr.piT u) ∈ (conjPrime₂ P).asIdeal := by
    rw [mem_conjP]
    show cO X.E (cO X.E (Pr.piT u)) ∈ P.asIdeal
    rw [cO_cO]
    exact hmem
  have h0 : X.conjO (Pr.piT u) ≠ 0 := by
    intro h
    apply hPr.piT_ne_zero u
    rw [← cO_cO (Pr.piT u)]
    show cO X.E (X.conjO (Pr.piT u)) = 0
    rw [h, map_zero]
  obtain ⟨w, hw⟩ := owedS_exists_prime τ h0
    (fun hu => (conjPrime₂ P).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem' hu))
  refine ⟨w, fun τ' => ?_⟩
  rw [embO_of_Kq (conjO_mem_Kq hX (hPr.piT_Kq u)) τ' τ]
  exact hw
end Formalism.L2.Col
