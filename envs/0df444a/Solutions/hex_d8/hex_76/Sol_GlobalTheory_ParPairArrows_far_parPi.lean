-- Prove2me | solution 1 for GlobalTheory.ParPairArrows.far_parPi
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:05:02.566725+00:00
-- url     : https://prove2.me/submissions/c8e93fb2-503c-488d-ba2e-d8e928220ebe

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParameStatement
import Definitions.hex_7c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsColumnArrows
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Theorems.hex_43.hex_01.Thm_GlobalTheory_ParPairArrows_a_add_le
import Theorems.hex_c2.hex_24.Thm_GlobalTheory_ParPairArrows_a_le_of_le
import Theorems.hex_07.hex_8e.Thm_GlobalTheory_ParPairArrows_cen_bounds
import Theorems.hex_65.hex_86.Thm_GlobalTheory_ParPairArrows_low_bound
import Theorems.hex_59.hex_ff.Thm_GlobalTheory_SignedHC_GridData_mem_parPi
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
namespace GlobalTheory.SignedHC
private theorem portHelperd7cad2c69c7b {S : SPar} {x : ℚ} : x ∈ entries S ↔ ∃ s, (x, s) ∈ S := by
  simp [entries]
end GlobalTheory.SignedHC
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.ParPairArrows
open GlobalTheory.SignedHC Finset
variable (G : GridData)

theorem solution (hN : G.NearMid) (hs : 1 ≤ G.s) (hγ : (G.s : ℚ) + 4 ≤ G.ga) {i : ℕ} (hi : i < G.m) :
    FarFrom (G.cen (G.m - i) : ℚ) (((G.s : ℚ) + 2) / 2) (G.parPi i) := by
  intro x hx
  obtain ⟨b, hb⟩ := GlobalTheory.SignedHC.portHelperd7cad2c69c7b.1 hx
  obtain ⟨hc1, hc2⟩ := cen_bounds G hN hi
  rcases GridData.mem_parPi.1 hb with ⟨l, hl, he⟩ | ⟨hq, _⟩ | ⟨l', h1, h2, hq, _⟩
  · have hx' : x = G.a l := congrArg Prod.fst he
    subst hx'
    by_cases hlt : l < G.m - i
    · have := a_add_le G (show l + 1 ≤ G.m - i by omega)
      rw [le_abs]; left; linarith
    · have := a_le_of_le G (show G.m - i ≤ l by omega)
      rw [le_abs]; right; linarith
  · have := low_bound G hN hs hi.le (Or.inl hq)
    rw [le_abs]; right; linarith
  · have := low_bound G hN hs hi.le (Or.inr ⟨l', h1, h2, hq⟩)
    rw [le_abs]; right; linarith
