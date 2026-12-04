-- Prove2me | Theorems.hex_05.hex_60.Thm_Formalism_L2_PairingIndexBounds_Rec_eqOffSplit_dvd
-- name    : Formalism.L2.PairingIndexBounds.Rec.eqOffSplit_dvd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:28:23.607246+00:00
-- url     : https://prove2.me/theorems/0560ac96-08fa-5133-a884-aa9da056e4f5
-- title:
--   Rec: eq Off Split dvd
-- statement:
--   The Rec construction uses the eq Off Split dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/MovesComposeOfParts.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/MovesComposeOfParts.lean#L21-L27

import Definitions.hex_53.hex_5d.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_SplitElementExistsHolds
import Definitions.hex_76.hex_62.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_ModelXiAll
import Definitions.hex_26.hex_ed.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_MovesComposeOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Mv Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity

theorem Formalism.L2.PairingIndexBounds.Rec.eqOffSplit_dvd (D : D7) {N : ℕ} {L L₀ : Submodule (𝓞 D.host.E) (Fin N → D.host.E)} {a w : 𝓞 D.host.E}
    (hL : (∀ x ∈ L, a • x ∈ L₀) ∧ ∀ x ∈ L₀, a • x ∈ L) (hw : a ∣ w) :
    (∀ x ∈ L, w • x ∈ L₀) ∧ ∀ x ∈ L₀, w • x ∈ L := by sorry
