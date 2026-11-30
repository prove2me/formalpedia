-- Prove2me | solution 1 for GlobalTheory.PDA.PDPoly.IsStd.not_isLev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:27:48.045191+00:00
-- url     : https://prove2.me/submissions/70b326bf-0f61-4db8-ac7b-56929e2f36ac

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Theorems.hex_ed.hex_fc.Thm_GlobalTheory_PDA_fil_eq_dpFil
import Theorems.hex_2b.hex_5f.Thm_GlobalTheory_PDA_PDPoly_e_one_mem_ext
import Theorems.hex_ee.hex_23.Thm_GlobalTheory_Cris_ExpBij_dpow_mem_dpFil


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B] {J : Ideal B}
attribute [instance] PDPoly.ring PDPoly.alg
namespace GlobalTheory.PDA
namespace PDPoly.IsStd
theorem _root_.solution [Nontrivial B] {Q : PDPoly B} {δ : DividedPowers J}
    {η : DividedPowers (Q.ext J)} (h : Q.IsStd δ η) (N : ℕ) : ¬ IsLev η N := by
  intro hN
  have := GlobalTheory.Cris.ExpBij.dpow_mem_dpFil η (Q.e_one_mem_ext J) N
  rw [h.var, ← fil_eq_dpFil, hN] at this
  exact Q.e.ne_zero N this
end PDPoly.IsStd
end GlobalTheory.PDA
