-- Prove2me | solution 1 for UpperTheory.V.J.Wu.norm_eq_one_of_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:50:03.60456+00:00
-- url     : https://prove2.me/submissions/abf3ee11-895b-49c2-a03b-7bbb16d11b23

import Definitions.hex_43.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ContinuousResP
import Definitions.hex_1c.hex_25.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ComplY
import Definitions.hex_94.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormEmbeddingIntegerLeOne
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousExtensionAdicCompletion
import Definitions.hex_d9.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_ScalarIrreducibility_WtUnit
import Theorems.hex_d6.hex_ae.Thm_UpperTheory_V_J_Wu_norm_le_one_of_near
import Theorems.hex_e6.hex_b1.Thm_UpperTheory_V_J_Wu_ball_lt
import Theorems.hex_59.hex_1a.Thm_UpperTheory_V_J_Wu_ball_le
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one
import Theorems.hex_a1.hex_66.Thm_GlobalTheory_JHMult_Step_not_le
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.W
open UpperTheory UpperTheory.V UpperTheory.V.J UpperTheory.V.J.Wu
variable {F : Type} [Field F] [NumberField F] {l : ℕ} [Fact l.Prime] {w : Plc F}
namespace UpperTheory.V.J.Wu
theorem _root_.solution {u : Qbar l} (h : ‖u - 1‖ ≤ ((l : ℝ)⁻¹) ^ 2) : ‖u‖ = 1 := by
  have hl : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
  have h1 : ‖u - 1‖ < 1 := h.trans_lt (ball_lt.trans (inv_lt_one_of_one_lt₀ (by linarith)))
  have e : (1 : Qbar l) = u + -(u - 1) := by ring
  have h2 : (1 : ℝ) ≤ max ‖u‖ ‖u - 1‖ := by
    have := IsUltrametricDist.norm_add_le_max u (-(u - 1))
    rwa [← e, norm_one, norm_neg] at this
  have h3 : 1 ≤ ‖u‖ := by
    rcases le_max_iff.1 h2 with h4 | h4
    · exact h4
    · exact absurd h4 (not_le.2 h1)
  exact le_antisymm (norm_le_one_of_near ball_le h) h3
end UpperTheory.V.J.Wu
