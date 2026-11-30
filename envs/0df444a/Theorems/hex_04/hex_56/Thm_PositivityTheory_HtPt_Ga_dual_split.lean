-- Prove2me | Theorems.hex_04.hex_56.Thm_PositivityTheory_HtPt_Ga_dual_split
-- name    : PositivityTheory.HtPt.Ga.dual_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:43:58.466003+00:00
-- url     : https://prove2.me/theorems/0456d12a-cd3c-5282-bad2-ee835f1a8310
-- title:
--   Ga: dual split
-- statement:
--   The Ga construction uses the dual split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/DualUnique.lean#L43-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/DualUnique.lean#L43-L73

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_9b.hex_25.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GaGram
import Definitions.hex_17.hex_d6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GaSurj
import Definitions.hex_ac.hex_79.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_DualUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ga
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {N : ℕ}

theorem PositivityTheory.HtPt.Ga.dual_split [Module.Projective A M] (y : Fin N → M) (t : A) (G : Matrix (Fin N) (Fin N) A)
    (hs : ∀ x : M, ∃ a : Fin N → A, ∃ x' : M, x = ∑ j, a j • y j + t • x')
    (i : Module.Dual A M →ₗ[A] (Fin N → A))
    (hi : ∀ w j, ∃ z, ∑ l, i w l * G l j = w (y j) + t * z) :
    ∃ r : (Fin N → A) →ₗ[A] Module.Dual A M, ∀ w, ∃ w', r (i w) = w + t • w' := by sorry
