-- Prove2me | solution 1 for GlobalTheory.LocGL.IwahoriFactor.minus_plus_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:23:53.394173+00:00
-- url     : https://prove2.me/submissions/bd8b6aab-9fab-4202-b427-1a01eb680fa2

import Mathlib
import Definitions.hex_ad.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EmbedsLevelZeroDepthZero
import Definitions.hex_36.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsJLeviMulJPlus
import Theorems.hex_8e.hex_40.Thm_GlobalTheory_LocGL_IwahoriFactor_conj_mem_jPlus
import Theorems.hex_db.hex_46.Thm_GlobalTheory_LocGL_IwahoriFactor_minus_levi_plus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.IwahoriFactor
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
  [Fintype n] [DecidableEq n]
namespace GlobalTheory.LocGL.IwahoriFactor
theorem _root_.solution (e : (Σ a, m a) ≃ n) {g : GL n k} (hg : g ∈ proRad k e) :
    ∃ c ∈ jMinus k e, ∃ u ∈ jPlus k e, ∃ d ∈ jLevi k e, g = c * u * d := by
  obtain ⟨c, hc, d, hd, u, hu, rfl⟩ := minus_levi_plus e hg
  exact ⟨c, hc, _, conj_mem_jPlus e hd hu, d, hd, by group⟩
end GlobalTheory.LocGL.IwahoriFactor
