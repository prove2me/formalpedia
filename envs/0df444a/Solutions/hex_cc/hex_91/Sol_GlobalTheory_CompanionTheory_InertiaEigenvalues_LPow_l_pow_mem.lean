-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InertiaEigenvalues.LPow.l_pow_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:33:29.04707+00:00
-- url     : https://prove2.me/submissions/8fe9910e-3906-4139-ab42-e61104047b4f

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_59.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfInvPiModXiPowBoundedDenominator
import Theorems.hex_bc.hex_5d.Thm_GlobalTheory_CompanionTheory_InertiaEigenvalues_LPow_geom_ring
import Theorems.hex_76.hex_0b.Thm_GlobalTheory_CompanionTheory_InertiaEigenvalues_LPow_pow_mem_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertiaEigenvalues GlobalTheory.CompanionTheory.InertiaEigenvalues.LPow
namespace GlobalTheory.CompanionTheory.InertiaEigenvalues.LPow
theorem _root_.solution (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (k n M : ℕ)
    (hM : 1 ≤ M) (hk : k ≤ (l - 1) * n) :
    ((l : ℕ) : Ainf l) ^ (n + M - 1) ∈ Ideal.span {AI.π₁ ^ k, AI.ξ ^ M} := by
  obtain ⟨v, hv⟩ := geom_ring (Fact.out : l.Prime) AI.π₁
  have e : 1 + AI.π₁ = WittVector.teichmuller l AI.ε1 := by
    rw [LocAinf.π₁]; ring
  rw [e] at hv
  exact pow_mem_span AI.π₁ AI.ξ (l : Ainf l) v (l - 1) k n M hv hM hk
end GlobalTheory.CompanionTheory.InertiaEigenvalues.LPow
