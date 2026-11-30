-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZcDual.dualCl_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:41:35.021101+00:00
-- url     : https://prove2.me/submissions/0399c8f0-2edc-452d-b5b0-8107e5c84895

import Mathlib
import Definitions.hex_9f.hex_02.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_LSegJacquet
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_e5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairingEquivContra
import Definitions.hex_2e.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassTwistNeg
import Theorems.hex_1d.hex_1c.Thm_GlobalTheory_SmGL_isSmooth_contra


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZcDual
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.ZcDual
theorem _root_.solution (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (x : IrrGL k) :
    dualCl x = IrrGL.of (contra x.rep) (isSmooth_contra _) (isIrreducible_contra hA _ x.2.rep.smooth x.2.rep.irr) := by
  unfold dualCl
  rw [dif_pos (isIrreducible_contra hA _ x.2.rep.smooth x.2.rep.irr)]
end GlobalTheory.CompanionTheory.ZcDual
