-- Prove2me | Theorems.hex_0e.hex_85.Thm_GlobalTheory_CompanionTheory_BZNuPair_DerComap_whitKer_jac_eq_map
-- name    : GlobalTheory.CompanionTheory.BZNuPair.DerComap.whitKer_jac_eq_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:26:02.474019+00:00
-- url     : https://prove2.me/theorems/0e856bea-bda1-5e92-a166-61f62c87dc9b
-- title:
--   Der Comap: whit Ker jac eq map
-- statement:
--   The Der Comap construction uses the whit Ker jac eq map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerKernelPullbackJacquet.lean#L258-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerKernelPullbackJacquet.lean#L258-L286

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_1e.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhitKerLeComapMap
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StdMaxParabolicRadicalLeBlockUnipotentRadical
import Definitions.hex_e2.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerKernelPullbackJacquet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.CompanionTheory.BZNuPair
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZNuPair GlobalTheory.CompanionTheory.BZNuPair.DerComap
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {N : ℕ} (d : Fin 2 → ℕ) (h : ∑ a, d a = N)
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.BZNuPair.DerComap.whitKer_jac_eq_map (ψ : AddChar k Circle) (π : Representation ℂ (GL (Fin N) k) V) :
    whitKer ψ d (jac (stdBlocks d h) π) =
      (twKer π (derUnip k N (d 0)) (derChar k ψ N (d 0))).map
        (Submodule.mkQ (twKer π (unipRad k (stdBlocks d h)) 1)) := by sorry
