-- Prove2me | solution 1 for Formalism.L2.Col.existsUnique_sees
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:07:24.187046+00:00
-- url     : https://prove2.me/submissions/19ba82f2-0467-43c2-8bb0-3ebca9c10945

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Theorems.hex_d6.hex_dd.Thm_Formalism_L2_Col_pullW_injective
import Theorems.hex_5d.hex_e0.Thm_Formalism_L2_Col_pullW_bijective
import Theorems.hex_80.hex_55.Thm_Formalism_L2_Col_pullW_bar_bijective
import Theorems.hex_71.hex_16.Thm_P2M_Formalism_L2_Col_conjP_conjP___e05468ada6ac
import Theorems.hex_08.hex_05.Thm_Formalism_L2_Col_seenC_not_bar
import Theorems.hex_a9.hex_c8.Thm_Formalism_L2_Col_seenBarC_not_P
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
    (hw : (Pr.T u : 𝓞 X.K) ∈ w.asIdeal) (P : {P // P ∈ Pr.vT u}) : ∃! τ : X.Tau, SeesP w τ P.1 ∨ SeesPbar w τ P.1 := by
  rcases seenC_or_seenBarC hX hPr u w hw with hs | hs
  · obtain ⟨τ, hτ⟩ := (pullW_bijective hX hPr u w hs).2 P
    have hτ' : pullW τ w = P.1 := congrArg Subtype.val hτ
    refine ⟨τ, Or.inl hτ', ?_⟩
    rintro τ' (h' | h')
    · exact pullW_injective hX hPr u w hw ((show pullW τ' w = P.1 from h').trans hτ'.symm)
    · exact absurd h' (hs.not_bar hPr τ' P)
  · obtain ⟨τ, hτ⟩ := (pullW_bar_bijective hX hPr u w hs).2 P
    have hτ' : conjPrime₂ (pullW τ w) = P.1 := congrArg Subtype.val hτ
    have hτ'' : pullW τ w = conjPrime₂ P.1 := by rw [← hτ', conjP_conjP'₂]
    refine ⟨τ, Or.inr hτ'', ?_⟩
    rintro τ' (h' | h')
    · exact absurd h' (hs.not_P hPr τ' P)
    · exact pullW_injective hX hPr u w hw ((show pullW τ' w = conjPrime₂ P.1 from h').trans hτ''.symm)
end Formalism.L2.Col
