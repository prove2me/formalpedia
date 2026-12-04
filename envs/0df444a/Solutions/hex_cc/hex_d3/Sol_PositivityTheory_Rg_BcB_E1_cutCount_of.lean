-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.E1.cutCount_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:08:03.790486+00:00
-- url     : https://prove2.me/submissions/9753e0ca-2262-4656-bf8e-5e9cae9cce25

import Definitions.hex_de.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_SFunOf
import Definitions.hex_c9.hex_e0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_AdmissibleLeHolds
import Definitions.hex_ca.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_CutCountOf
import Theorems.hex_4e.hex_a3.Thm_Formalism_L2_Col_GFam_wt_eq
import Theorems.hex_27.hex_e5.Thm_Formalism_L2_Col_GSD_wt_eq
import Theorems.hex_9d.hex_ec.Thm_PositivityTheory_Rg_BcB_E1_wt_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.Rg.Rs
open scoped ENNReal Pointwise
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E1
attribute [local instance] borelH
namespace PositivityTheory.Rg.BcB.E1
theorem _root_.solution (h1 : RedBasic) (h2 : CutRed) (h3 : WtCount) : CutCount := by
  intro E _ _ _ a b D Ω hΩ
  obtain ⟨C₁, p₁, r₁⟩ := h2 E a
  obtain ⟨C₂, p₂, r₂⟩ := h2 E b
  have hI := h3 E a b D Ω hΩ (2 * (a + b)) le_rfl
  set M := 2 * (a + b)
  set I := ∫⁻ x, ENNReal.ofReal (wt x ^ (-(2 * M : ℤ))) * cnt (ratH E a b) Ω x ∂D.ν with hI'
  refine ⟨(1 + C₁ + C₂) ^ (2 * M) * I.toReal, 2 * M, by positivity, fun τ hτ => ?_⟩
  rw [mul_right_comm, ← mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hI, hI',
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => Set.indicator_apply_le' (fun hx => ?_) fun _ => zero_le
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 ?_)
  have s₁ := ((h1 E a).2.1 x.1).1
  have s₂ := ((h1 E b).2.1 x.2).1
  have t₁ := r₁ τ hτ _ hx.1
  have t₂ := r₂ τ hτ _ hx.2
  rw [wt_eq, _root_.zpow_neg, show (2 * M : ℤ) = ((2 * M : ℕ) : ℤ) by push_cast; ring, zpow_natCast, ← div_eq_mul_inv,
    one_le_div₀ (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
end PositivityTheory.Rg.BcB.E1
