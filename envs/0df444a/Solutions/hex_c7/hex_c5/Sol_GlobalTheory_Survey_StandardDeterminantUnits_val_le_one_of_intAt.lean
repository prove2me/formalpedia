-- Prove2me | solution 1 for GlobalTheory.Survey.StandardDeterminantUnits.val_le_one_of_intAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:44:25.36973+00:00
-- url     : https://prove2.me/submissions/9be3d056-971b-42f6-b144-1b756d032f57

import Mathlib
import Definitions.hex_d6.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardDeterminantUnit
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Counterexamples_PlaceInjectivity_StandardDeterminantUnits
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.StandardDeterminantUnits
open Formalism.L2.Col Formalism.HermitianLatticesTheory GlobalTheory.IndefiniteRowSideFullHecke.StandardDeterminantUnit
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
omit [StarRing E]
namespace GlobalTheory.Survey.StandardDeterminantUnits
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {a : E} (h : IntAt P a) : P.valuation E a ≤ 1 := by
  obtain ⟨r, s, hs, hsa⟩ := h
  have h1 : P.valuation E (algebraMap (𝓞 E) E s) = 1 :=
    (P.valuation_eq_one_iff_notMem (K := E)).2 hs
  have h2 : P.valuation E (algebraMap (𝓞 E) E r) ≤ 1 := P.valuation_le_one r
  rw [← hsa, map_mul, h1, one_mul] at h2
  exact h2
end GlobalTheory.Survey.StandardDeterminantUnits
