-- Prove2me | Theorems.hex_0d.hex_ab.Thm_Formalism_QuantumDeterminants_WirtingerDerivatives_wirtBar_fun
-- name    : Formalism.QuantumDeterminants.WirtingerDerivatives.wirtBar_fun
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T00:42:10.959469+00:00
-- url     : https://prove2.me/theorems/0dab70df-f293-46e8-bd38-e0a1fd591e90
-- title:
--   Wirtinger Derivatives: wirt Bar fun
-- statement:
--   The Wirtinger Derivatives construction uses the wirt Bar fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FormalDegreeBessel/FormalDegreeRatio/WRWeyl.lean#L122-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FormalDegreeBessel/FormalDegreeRatio/WRWeyl.lean#L122-L125

import Definitions.hex_6a.hex_69.Def_Formalism_FormalDegreeBessel_StatementWR
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
open Filter
noncomputable section
open Formalism Formalism.QuantumDeterminants
open Formalism.QuantumDeterminants.WirtingerDerivatives
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.QuantumDeterminants.WirtingerDerivatives.wirtBar_fun (l : Fin m) (g : (Fin m → ℂ) → E) :
    wirtBar l g = fun y => Wc (Pi.single l 1) (Pi.single l Complex.I) Complex.I (fderiv ℝ g y) := by sorry
