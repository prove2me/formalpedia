-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.LiftRowCohF.ffP_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:10:45.363613+00:00
-- url     : https://prove2.me/submissions/b2e0edc3-b354-4348-bc42-6d759ca72ed0

import Mathlib
import Definitions.hex_02.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_LiftRowCohT
import Definitions.hex_25.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_LiftRowCohF
import Theorems.hex_df.hex_59.Thm_P2M_PI_DCRelEquiv_UnitaryGroupMassFormula_gmap_mul__68e6ad09550b
import Theorems.hex_a2.hex_b9.Thm_P2M_PI_UnitaryGroupMassFormula_BetaModX_gmap_mul__e9fd65a91f33
import Theorems.hex_b3.hex_9e.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_isom_app
import Theorems.hex_1d.hex_24.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_mem_orth_iff
import Theorems.hex_a9.hex_98.Thm_PI_SRW_mem_orth_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Saturated
open PI.DCRelEquiv.UnitaryGroupMassFormula (mem_orth_iff isom_app gmap_mul')
open LiftRowCohT
open Formalism.L2.SG.Pf.RowForm.LiftRowCohF
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace Formalism.L2.SG.Pf.RowForm.LiftRowCohF
theorem _root_.solution {p q : Fin r → S.V} {H : Submodule E S.V} (hp : ∀ a, p a ∈ H) (hq : ∀ a, q a ∈ H)
    (c d : Fin r → E) : ffP p q c d ∈ H := by
  unfold ffP
  exact H.add_mem (H.sum_mem fun a _ => H.smul_mem _ (hp a)) (H.sum_mem fun a _ => H.smul_mem _ (hq a))
end Formalism.L2.SG.Pf.RowForm.LiftRowCohF
