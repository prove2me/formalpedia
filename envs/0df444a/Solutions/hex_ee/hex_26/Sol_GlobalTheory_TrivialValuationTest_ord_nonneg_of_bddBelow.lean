-- Prove2me | solution 1 for GlobalTheory.TrivialValuationTest.ord_nonneg_of_bddBelow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:22:18.322796+00:00
-- url     : https://prove2.me/submissions/8d32d44a-1159-491d-aecf-19aedc7edd65

import Mathlib
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_b3.hex_86.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_RegularityFirstClauseBot
import Theorems.hex_17.hex_9f.Thm_GlobalTheory_TrivialValuationTest_ordQ_smul
import Theorems.hex_be.hex_3f.Thm_Formalism_L2_PjFree_isVal_valSet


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
theorem _root_.solution {C : ((E →+* ℂ) × ℕ → ℕ) → ℕ → Submodule c.F (Rul Xo c)} (h : RegularityR1Quotient Xo c C)
    {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} {f : Rul Xo c} (hf : f ∈ C a n) (la : HeightOneSpectrum (𝓞 c.F)) (N : ℕ)
    (hb : ∀ v ∈ valSet Xo c (algCls Xo c) la, ((-(N : ℝ) : ℝ) : EReal) ≤ v f) (q : QPt Xo c) :
    0 ≤ ordQ Xo c q f := by
  obtain ⟨π, hπ⟩ := la.valuation_exists_uniformizer c.F
  have hπ0 : π ≠ 0 := by rintro rfl; simp at hπ; exact absurd hπ.symm WithZero.exp_ne_zero
  have hN : vLa la (π ^ N) = N := by
    simp [vLa, map_pow, hπ, ← WithZero.exp_nsmul]
  rw [← ordQ_smul q (pow_ne_zero N hπ0) f]
  refine h a n _ ((C a n).smul_mem _ hf) ⟨la, fun v hv => ?_⟩ q
  rw [(isVal_valSet la v hv).smul _ _ (pow_ne_zero N hπ0), hN]
  calc (0 : EReal) = ((((N : ℤ) : ℝ)) : EReal) + ((-(N : ℝ) : ℝ) : EReal) := by
        rw [← EReal.coe_add]; simp
    _ ≤ _ := add_le_add le_rfl (hb v hv)
end GlobalTheory.TrivialValuationTest
