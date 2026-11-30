-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.hc_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:35:04.256329+00:00
-- url     : https://prove2.me/submissions/85f83174-9b74-498a-923f-86a40ab775c4

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Theorems.hex_4f.hex_23.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_abs_sub_le_int_l1_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds
variable {n : ℕ}
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution {lam : Fin n → ℝ} (hlam : IsHCParam lam) {G : ℝ} (hgap : AllGaps lam G) (ν : Fin n → ℤ)
    (hν : (nat1 ν : ℝ) < G) : IsHCParam (lam + fun s => (ν s : ℝ)) := by
  have h' : StrictAnti lam ∧ ∀ a, ∃ m : ℤ, lam a - ((n : ℝ) - 1) / 2 = (m : ℝ) := hlam
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · have hne : a ≠ b := ne_of_lt hab
    have h1 := hgap a b hne
    have h2 := (abs_le.mp (abs_sub_le_int_l1_norm ν hne)).1
    have h3 := h'.1 hab
    have h4 : |lam a - lam b| = lam a - lam b := abs_of_pos (by linarith)
    rw [h4] at h1
    show lam b + (ν b : ℝ) < lam a + (ν a : ℝ)
    linarith
  · obtain ⟨m, hm⟩ := h'.2 a
    refine ⟨m + ν a, ?_⟩
    show lam a + (ν a : ℝ) - ((n : ℝ) - 1) / 2 = ((m + ν a : ℤ) : ℝ)
    push_cast
    linarith
end Formalism.MainNotions.LowestKTypeMultiplicity
