-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_term_eq_979a1c7d871d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:12:28.098989+00:00
-- url     : https://prove2.me/submissions/ed364b70-d6db-4478-9a2f-82d439ff721b

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_8f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreConstantClosedForm
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory Finset
open scoped InnerProductSpace
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm
namespace GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm
theorem _root_.solution (h0 : ZonalBilinearFormula.Statement) (a b : ℕ) :
    ∫ p, kernelL ⟪(p.1 : E3), (p.2 : E3)⟫_ℝ * (height p.1 ^ a * height p.2 ^ b) ∂pairMeasure =
      -(1 / 2) * uniformMean (fun t : ℝ => t ^ a) * uniformMean (fun t : ℝ => t ^ b) -
        (1 / 4) * ∫ c in (-1 : ℝ)..1,
          centredPrimitive (Polynomial.X ^ a) c * centredPrimitive (Polynomial.X ^ b) c /
            (1 - c ^ 2) := by
  have h := h0.1 (Polynomial.X ^ a) (Polynomial.X ^ b)
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at h
  rw [← h]
  congr 1
  funext p
  ring
end GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm
