-- Prove2me | solution 1 for GlobalTheory.T.lazard_additive_law_wittVectorFractionField_mod_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:07:11.309364+00:00
-- url     : https://prove2.me/submissions/1676b305-e1eb-41a8-adc9-dc80daa47fbb

import Mathlib
import Definitions.hex_2c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LazardAdditiveLawWittVectorFractionFieldModP
import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_67.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LazardAdditiveLawWittVectorFractionFieldModPStatement
import Theorems.hex_cd.hex_a2.Thm_GlobalTheory_Katz_lazard_mod_p_frac


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] (d N : ℕ) (e : MvPowerSeries (Fin d ⊕ Fin d) (Fr p k)), 2 ≤ N → (∀ γ : Fin d ⊕ Fin d →₀ ℕ, γ.degree ≠ N → coeff γ e = 0) → cob2 (addLaw (Fr p k) d) e ∈ intBy p k _ p → swap e - e ∈ intBy p k _ p → ∃ h : MvPowerSeries (Fin d) (Fr p k), (∀ α : Fin d →₀ ℕ, α.degree ≠ N → coeff α h = 0) ∧ e - cob1 (addLaw (Fr p k) d) h ∈ intBy p k _ p := by
  first | exact @GlobalTheory.Katz.lazard_mod_p_frac | exact GlobalTheory.Katz.lazard_mod_p_frac | (intros; apply GlobalTheory.Katz.lazard_mod_p_frac <;> assumption)
end _root_.GlobalTheory.T
