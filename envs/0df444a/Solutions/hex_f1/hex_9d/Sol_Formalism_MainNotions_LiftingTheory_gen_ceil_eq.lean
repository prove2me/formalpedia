-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.gen_ceil_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:02:16.440871+00:00
-- url     : https://prove2.me/submissions/45506a31-7c7c-4538-96cf-75704ef65edb

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (l s : ℕ) (hl : 3 ≤ l) :
    ⌈(s : ℝ) / ((l : ℝ) - 1)⌉₊ = (s + (l - 2)) / (l - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have e1 : (((m + 2 : ℕ) : ℝ) - 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  have e2 : m + 2 - 2 = m := by omega
  have e3 : m + 2 - 1 = m + 1 := by omega
  rw [e1, e2, e3]
  have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ hpos]
    have h := Nat.lt_mul_div_succ (s + m) (show 0 < m + 1 by omega)
    have h' : s ≤ (s + m) / (m + 1) * (m + 1) := by
      have : (m + 1) * ((s + m) / (m + 1) + 1) = (s + m) / (m + 1) * (m + 1) + (m + 1) := by ring
      omega
    exact_mod_cast h'
  · have h := Nat.le_ceil ((s : ℝ) / ((m + 1 : ℕ) : ℝ))
    rw [div_le_iff₀ hpos] at h
    have h' : s ≤ ⌈(s : ℝ) / ((m + 1 : ℕ) : ℝ)⌉₊ * (m + 1) := by exact_mod_cast h
    have : (s + m) / (m + 1) < ⌈(s : ℝ) / ((m + 1 : ℕ) : ℝ)⌉₊ + 1 := by
      rw [Nat.div_lt_iff_lt_mul (show 0 < m + 1 by omega)]
      have : (⌈(s : ℝ) / ((m + 1 : ℕ) : ℝ)⌉₊ + 1) * (m + 1) =
        ⌈(s : ℝ) / ((m + 1 : ℕ) : ℝ)⌉₊ * (m + 1) + (m + 1) := by ring
      omega
    omega
end Formalism.MainNotions.LiftingTheory
