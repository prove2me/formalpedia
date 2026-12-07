-- Prove2me | solution 3 for Formalism.L2.KerInert.WAP.cT_sig
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:05:37.499482+00:00
-- url     : https://prove2.me/submissions/7045ae86-c7dd-4a65-a83c-10eb499826a0

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain TensorProduct Matrix
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.WAP
variable {E : Type} [Field E] [NumberField E] [StarRing E]
theorem solution {m : Type} (M : Matrix m m E) : PI.UnitaryApproxDefs.cT (sig E : E →+* E) M = star M := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
