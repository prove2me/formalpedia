-- Prove2me | Theorems.hex_0f.hex_13.Thm_Formalism_L2_KerInert_MMFour_atLogV_rename
-- name    : Formalism.L2.KerInert.MMFour.atLogV_rename
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:20:10.496478+00:00
-- url     : https://prove2.me/theorems/0f13c6b2-8ab5-523b-8958-6db60b2b94a9
-- title:
--   MMFour: at Log V rename
-- statement:
--   The MMFour construction uses the at Log V rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMFour.lean#L110-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMFour.lean#L110-L124

import Definitions.hex_a3.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMM
import Definitions.hex_9b.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntTens
import Definitions.hex_89.hex_b8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMFour
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC Formalism.L2.KerInert.IntTens
variable {D : D7} {N N' n n' m m' : ℕ} (eR : Fin N' ≃ Fin n' × Fin m') (eC : Fin N ≃ Fin n × Fin m)
variable {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (Λ : AddSubgroup ℂ)
  (C : WeierstrassCurve.VariableChange ℂ_[p]) (wq : PowerSeries ℂ_[p])

theorem Formalism.L2.KerInert.MMFour.atLogV_rename {r : ℕ} (v : Fin r → (D.what₂.Tau × Fin m' × Fin m → ℂ_[p]))
    (v₄ : Fin (n' * n * r) → (D.what₂.Tau × Fin N' × Fin N → ℂ_[p]))
    (hv₄ : ∀ P i I J k, v₄ (eIdx n' n r (P, i)) (blkIdx D eR eC I J k) = if P = (I, J) then v i k else 0)
    (I : Fin n') (J : Fin n) (F : MvPowerSeries (D.what₂.Tau × Fin m' × Fin m) ℂ_[p]) :
    atLogV D lam Λ C wq v₄ (MvPowerSeries.rename (blkIdx D eR eC I J) F) =
      MvPowerSeries.rename (idxK r I J) (atLogV D lam Λ C wq v F) := by sorry
