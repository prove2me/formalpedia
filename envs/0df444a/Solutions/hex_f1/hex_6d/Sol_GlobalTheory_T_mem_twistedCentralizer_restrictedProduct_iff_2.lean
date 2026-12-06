-- Prove2me | solution 2 for GlobalTheory.T.mem_twistedCentralizer_restrictedProduct_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:45:47.587364+00:00
-- url     : https://prove2.me/submissions/d6e778d9-f3e0-4b42-b4b8-044525c5d6cd

import Mathlib
import Definitions.hex_e1.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTwistedCentralizerRestrictedProductIff
import Definitions.hex_1c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceFiniteAdeleRing
import Definitions.hex_da.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbEqFinsumTwTerm
import Definitions.hex_9e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTwistedCentralizerRestrictedProductIffStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_c1.hex_55.Thm_GlobalTheory_EulerAbs_mem_twCent_iff_forall_comp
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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X V : Type} {Y : V → Type} [Group X] [TopologicalSpace X] [∀ v, Group (Y v)] [∀ v, TopologicalSpace (Y v)] (pf : ∀ v, X →* Y v) (K : ∀ v, Subgroup (Y v)), GlobalTheory.RestrMeas.IsRestrGroup (GlobalTheory.RestrMeas.noArch X) pf K → ∀ (θ : X →* X) (θv : ∀ v, Y v →* Y v), (∀ v x, pf v (θ x) = θv v (pf v x)) → ∀ (δ x : X), x ∈ twCent θ δ ↔ ∀ v, pf v x ∈ twCent (θv v) (pf v δ) := by
  first | exact @GlobalTheory.EulerAbs.mem_twCent_iff_forall_comp | exact GlobalTheory.EulerAbs.mem_twCent_iff_forall_comp | (intros; apply GlobalTheory.EulerAbs.mem_twCent_iff_forall_comp <;> assumption)
end _root_.GlobalTheory.T
