-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZCentre.prodIrr_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:09:45.423524+00:00
-- url     : https://prove2.me/submissions/2561981d-b974-4f54-93f0-3e51eeb44522

import Mathlib
import Definitions.hex_23.hex_cf.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanNecTemp
import Definitions.hex_b6.hex_e6.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_PropsCos
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_88.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicInductionCentralCharacterProd
import Theorems.hex_1e.hex_6c.Thm_GlobalTheory_CompanionTheory_ZCentre_piTensor_scalar
import Theorems.hex_5e.hex_25.Thm_GlobalTheory_CompanionTheory_ZCentre_parInd_scalar
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZCentre
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
  [Fintype n] [DecidableEq n]
namespace GlobalTheory.CompanionTheory.ZCentre
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (h N : ℕ) (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N) (t : kˣ) (c : Fin h → ℂ),
    (∀ a, Zl.ScalarBy (x a) t (c a)) →
      ∀ v, prodIrr x hd (Matrix.GeneralLinearGroup.scalar (Fin N) t) v = (∏ a, c a) • v := by
  intro k _ _ _ _ h N x hd t c hc v
  exact parInd_scalar _ _ t _ (fun w => piTensor_scalar _ _ c (fun a v => hc a v) w) v
end GlobalTheory.CompanionTheory.ZCentre
