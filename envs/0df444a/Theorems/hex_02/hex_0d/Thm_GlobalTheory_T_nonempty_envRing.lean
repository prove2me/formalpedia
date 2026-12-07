-- Prove2me | Theorems.hex_02.hex_0d.Thm_GlobalTheory_T_nonempty_envRing
-- name    : GlobalTheory.T.nonempty_envRing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:26:05.072595+00:00
-- url     : https://prove2.me/theorems/020d1bb8-ebf5-5be0-aa90-097bcc23934b
-- title:
--   T: nonempty env Ring
-- statement:
--   The T construction uses the nonempty env Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EnvRingExistsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EnvRingExistsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_c5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EnvRingExists
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_4d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EnvRingExistsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nonempty_envRing : ∀ (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] (D : Delta l A) (J : Ideal A) (d p : A), J.FG → (l : A) ∈ J → d ∈ J → IsUnit (D.δ d) → IsAdicComplete J A → Nonempty (EnvRing D J d p) := by sorry
