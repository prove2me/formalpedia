-- Prove2me | solution 1 for GlobalTheory.EulerTwSplit.thF_mem_Kglob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:18:35.870095+00:00
-- url     : https://prove2.me/submissions/478341ae-5d7b-4126-9bac-0f6ffe9f6a30

import Mathlib
import Definitions.hex_df.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyPcRatFMem
import Definitions.hex_2d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMaxCompactGLOfCommuteEtaleCharpolyBounded
import Definitions.hex_cf.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralConjEtaleMemCentralizerMulIntegralGL
import Definitions.hex_bb.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertIntegralTwistedConjugatesTwistedCentralizer
import Definitions.hex_90.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryPointOfLocalFamily
import Definitions.hex_28.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatGLOfInvT
import Definitions.hex_f0.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocGLMemKglob
import Theorems.hex_a1.hex_e6.Thm_GlobalTheory_EulerTwSplit_theta_mem
import Theorems.hex_f8.hex_97.Thm_GlobalTheory_EulerTwU_mem_Kglob_iff
import Theorems.hex_0a.hex_1b.Thm_GlobalTheory_EulerTwU_pc_thF
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.EulerTwSplit
open GlobalTheory.EulerTw GlobalTheory.EulerTwU
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.EulerTwSplit
theorem _root_.solution {x : GL (Fin n) (Af E)} (hx : x ∈ Kglob E n) : thF E n x ∈ Kglob E n := by
  rw [mem_Kglob_iff] at hx ⊢
  intro v
  rw [pc_thF]
  exact theta_mem _ (conjLoc_spec _ v).2.2 (hx _)
end GlobalTheory.EulerTwSplit
