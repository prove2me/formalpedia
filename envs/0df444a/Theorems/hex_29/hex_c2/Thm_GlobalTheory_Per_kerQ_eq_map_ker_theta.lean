-- Prove2me | Theorems.hex_29.hex_c2.Thm_GlobalTheory_Per_kerQ_eq_map_ker_theta
-- name    : GlobalTheory.Per.kerQ_eq_map_ker_theta
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:38:35.2555+00:00
-- url     : https://prove2.me/theorems/29c2003e-a64a-59aa-8c77-39ccd8ea69bb
-- title:
--   Per: ker Q eq map ker theta
-- statement:
--   The Per construction uses the ker Q eq map ker theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/KerQEqMapKerTheta.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/KerQEqMapKerTheta.lean#L11-L25

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_8d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KerQEqMapKerTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Per

theorem GlobalTheory.Per.kerQ_eq_map_ker_theta (l : ℕ) [Fact l.Prime] :
    Formalism.Per.kerP l = (RingHom.ker (Formalism.Per.θ l)).map
      (algebraMap (Formalism.Per.Ainf l) (Formalism.Per.AinfP l)) := by sorry
