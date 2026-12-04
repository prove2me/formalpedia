-- Prove2me | Theorems.hex_37.hex_c3.Thm_GlobalTheory_GO_UniExt_le_of_forall_localized_eq
-- name    : GlobalTheory.GO.UniExt.le_of_forall_localized_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:53:28.109166+00:00
-- url     : https://prove2.me/theorems/37c3e4bf-da5a-58b7-aa15-8b8e43299d0d
-- title:
--   Uni Ext: le of forall localized eq
-- statement:
--   The Uni Ext construction uses the le of forall localized eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnimodularLatticeLocalConjSymm.lean#L103-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnimodularLatticeLocalConjSymm.lean#L103-L122

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_97.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnimodularLatticeLocalConjSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.GO
noncomputable section
open GlobalTheory GlobalTheory.GO GlobalTheory.GO.UniExt
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem GlobalTheory.GO.UniExt.le_of_forall_localized_eq {N N' : Submodule (𝓞 E) (Sp E n)}
    (h : ∀ Q : HeightOneSpectrum (𝓞 E), localization₂ Q.asIdeal N = localization₂ Q.asIdeal N') : N ≤ N' := by sorry
