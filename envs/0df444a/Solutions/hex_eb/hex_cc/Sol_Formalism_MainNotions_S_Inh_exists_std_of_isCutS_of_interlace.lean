-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.exists_std_of_isCutS_of_interlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:43:09.696753+00:00
-- url     : https://prove2.me/submissions/f694097d-5a04-45d4-a6fe-f0360d255570

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_dc.hex_3f.Thm_Formalism_MainNotions_S_Inh_big_cell_section_of_local_bessel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (D : Formalism.BasicNotions.D7) {k0 : ℕ} (hk : k0 + 1 = D.R.k) (L : LocBessel (k0 + 1) D.R.rS) (I : Set ℝ)
    (hε : ∀ i, L.ε i = epsSH D.R (Fin.cast (by rw [hk]) i)) (hc : L.c = cStd) (hI : Formalism.MainNotions.S.IsCutS L.u L.u' I)
    (hρ : ∃ ρ : Fin k0 → ℝ, Interlace L.u ρ ∧ Interlace L.u' ρ) : ∃ μsec, UnitaryLevelOperators.Std D hk L μsec I := by
  obtain ⟨μ, hμ⟩ := big_cell_section_of_local_bessel L
  exact ⟨μ, hε, hc, hμ, hI, hρ⟩
end Formalism.MainNotions.S.Inh
