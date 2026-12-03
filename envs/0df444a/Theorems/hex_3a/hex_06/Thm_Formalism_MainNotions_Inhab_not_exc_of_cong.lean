-- Prove2me | Theorems.hex_3a.hex_06.Thm_Formalism_MainNotions_Inhab_not_exc_of_cong
-- name    : Formalism.MainNotions.Inhab.not_exc_of_cong
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T07:00:09.501727+00:00
-- url     : https://prove2.me/theorems/3a068198-b82d-5138-a6bb-29169395124b
-- title:
--   Inhab: not exc of cong
-- statement:
--   The Inhab construction uses the not exc of cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/HostFam.lean#L122-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/HostFam.lean#L122-L163

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField
open scoped Pointwise

theorem Formalism.MainNotions.Inhab.not_exc_of_cong {M l g e c : ℕ} (hl : l.Prime) (hM : l ^ 4 ∣ M) (hM0 : 0 < M)
    (hg : g = 1 + M + M ^ 2 * c) (hbig : M ^ 7 ≤ g) (h1 : 1 ≤ e) (h9 : e ≤ 9) : ¬ Formalism.CyclotomicNorms.Exc g e l := by sorry
