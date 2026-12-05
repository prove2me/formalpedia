-- Prove2me | solution 1 for Formalism.L2.KerInert.FrLocB.intAt_prod
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:22:47.81854+00:00
-- url     : https://prove2.me/submissions/8df1d0f1-e04d-473e-9b4a-d8b3450bb529

import Definitions.hex_4c.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsFrONB
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_a8.hex_cd.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FrLocB
import Theorems.hex_61.hex_05.Thm_Formalism_L2_KerInert_FrLocB_intAt_mul
import Theorems.hex_23.hex_61.Thm_Formalism_L2_KerInert_FrLocB_intAt_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.FrLocB
open NumberField
variable {K : Type*} [Field K] (p : ℕ)
theorem solution {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IntAt p (f i)) : IntAt p (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using intAt_one (K := K) p
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact intAt_mul p (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
