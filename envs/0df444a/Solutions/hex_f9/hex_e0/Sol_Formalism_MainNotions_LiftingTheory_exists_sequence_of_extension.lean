-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.exists_sequence_of_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:35:44.965433+00:00
-- url     : https://prove2.me/submissions/28fb70b6-3e06-4471-9cee-afcc8462f7f1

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
import Theorems.hex_71.hex_7f.Thm_Formalism_MainNotions_LiftingTheory_recursiveSequence_stable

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
open Finset
variable {α : Type} (Q : ℕ → (ℕ → α) → Prop) (a : α) (h1 : ∀ c : ℕ → α, c 0 = a → Q 1 c)
  (hstep : ∀ R : ℕ, 1 ≤ R → ∀ c : ℕ → α, Q R c → ∃ e, Q (R + 1) (Function.update c R e))
include h1 hstep
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (hcongr : ∀ (R : ℕ) (c c' : ℕ → α), (∀ r < R, c r = c' r) → Q R c → Q R c') :
    ∃ c : ℕ → α, c 0 = a ∧ ∀ R : ℕ, 1 ≤ R → Q R c := by
  refine ⟨fun r => (h3F Q a h1 hstep r).1 r, (h3F Q a h1 hstep 0).2.1, fun R hR => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, R = n + 1 := ⟨R - 1, by omega⟩
  exact hcongr (n + 1) _ _ (fun r hr => recursiveSequence_stable Q a h1 hstep n r (by omega))
    (h3F Q a h1 hstep n).2.2
end Formalism.MainNotions.LiftingTheory
