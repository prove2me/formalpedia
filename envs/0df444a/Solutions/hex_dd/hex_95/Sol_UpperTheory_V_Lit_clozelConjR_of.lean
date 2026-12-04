-- Prove2me | solution 1 for UpperTheory.V.Lit.clozelConjR_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:49:53.064049+00:00
-- url     : https://prove2.me/submissions/89dfffc7-6883-4599-ad11-2931c5a8caad

import Mathlib
import Definitions.hex_65.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_GelfandKazhdanReal
import Definitions.hex_95.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_ClozelConjCOf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af
open UpperTheory UpperTheory.V UpperTheory.V.Lit
namespace UpperTheory.V.Lit
theorem _root_.solution (hF : FinExR) (h : ConjR) : Published.ClozelConjR := by
  intro F _ _ _ a ha π hπ σ
  obtain ⟨τ, hτ⟩ := hF F a π
  obtain ⟨π', h1, h2⟩ := h F a ha π hπ τ hτ σ
  obtain ⟨τ', hτ'⟩ := hF F a π'
  refine ⟨π', τ, τ', hτ, hτ', h1 τ' hτ', fun φ m hm => h2 _ m ?_⟩
  convert hm using 2
  exact RingHom.ext fun x => σ.symm_apply_apply _
end UpperTheory.V.Lit
