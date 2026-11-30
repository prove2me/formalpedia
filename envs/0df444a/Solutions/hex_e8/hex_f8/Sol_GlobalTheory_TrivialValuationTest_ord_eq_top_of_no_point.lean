-- Prove2me | solution 1 for GlobalTheory.TrivialValuationTest.ord_eq_top_of_no_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:21:23.055422+00:00
-- url     : https://prove2.me/submissions/927662cc-18b4-400b-ae31-b13941fecad4

import Mathlib
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_b3.hex_86.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_RegularityFirstClauseBot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TrivialValuationTest
open Formalism.L2.Pj Formalism.L2.PjFree NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.TrivialValuationTest
theorem _root_.solution {C : ((E →+* ℂ) × ℕ → ℕ) → ℕ → Submodule c.F (Rul Xo c)} (h : RegularityR2Quotient Xo c C)
    (la : HeightOneSpectrum (𝓞 c.F)) (h0 : valSet Xo c (algCls Xo c) la = ∅)
    {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} {f : Rul Xo c} (hf : f ∈ C a n) (q : QPt Xo c) : ordQ Xo c q f = ⊤ := by
  by_contra hne
  have := (h a n a n 0 Fin.elim0 f 0 le_rfl (fun i => i.elim0) hf ⟨la, 0, by simp [h0]⟩ q).2 hne
  rw [iInf_of_empty] at this
  simp at this
end GlobalTheory.TrivialValuationTest
