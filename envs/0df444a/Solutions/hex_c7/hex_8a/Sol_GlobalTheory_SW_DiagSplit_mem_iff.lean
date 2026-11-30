-- Prove2me | solution 1 for GlobalTheory.SW.DiagSplit.mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:17:21.689957+00:00
-- url     : https://prove2.me/submissions/6d5e9200-6572-4e36-8caa-f45c524e1a17

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_d1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledLatticeSplit
import Theorems.hex_dc.hex_69.Thm_GlobalTheory_SW_DiagSplit_EF_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DiagSplit
variable {E : Type} [Field E] [NumberField E] {r : ℕ}
variable [IsCMField E]
variable (X : Data E r)
variable {X}
namespace GlobalTheory.SW.DiagSplit
theorem _root_.solution {L : Lt E r} (hL : SelfD X L) (x : Fin r → E) :
    x ∈ L ↔ ∀ y ∈ L, pair (x ᵥ* skew X) y ∈ intTr E := by
  rw [hL.2 x]
  exact forall₂_congr fun y _ => EF_mem X x y
end GlobalTheory.SW.DiagSplit
