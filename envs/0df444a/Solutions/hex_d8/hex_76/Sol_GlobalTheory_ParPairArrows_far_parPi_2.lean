-- Prove2me | solution 2 for GlobalTheory.ParPairArrows.far_parPi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:45:55.090013+00:00
-- url     : https://prove2.me/submissions/a8d78c0b-44c9-45a6-9e53-a07a39688b36

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParameStatement
import Definitions.hex_7c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsColumnArrows
import Theorems.hex_c2.hex_24.Thm_GlobalTheory_ParPairArrows_a_le_of_le
import Theorems.hex_43.hex_01.Thm_GlobalTheory_ParPairArrows_a_add_le
import Theorems.hex_65.hex_86.Thm_GlobalTheory_ParPairArrows_low_bound
import Theorems.hex_07.hex_8e.Thm_GlobalTheory_ParPairArrows_cen_bounds
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_59.hex_ff.Thm_GlobalTheory_SignedHC_GridData_mem_parPi
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11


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
namespace GlobalTheory.ParPairArrows
theorem _root_.solution (hN : G.NearMid) (hs : 1 ≤ G.s) (hγ : (G.s : ℚ) + 4 ≤ G.ga) {i : ℕ} (hi : i < G.m) :
    FarFrom (G.cen (G.m - i) : ℚ) (((G.s : ℚ) + 2) / 2) (G.parPi i) := by
  intro x hx
  obtain ⟨b, hb⟩ := mem_entries.1 hx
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
end GlobalTheory.ParPairArrows
