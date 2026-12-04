-- Prove2me | Theorems.hex_11.hex_ff.Thm_Formalism_L2_KerInert_MMFour_atLogVA_blk
-- name    : Formalism.L2.KerInert.MMFour.atLogVA_blk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:19:58.992238+00:00
-- url     : https://prove2.me/theorems/11ff161c-8c29-5179-b84c-46336f59fda2
-- title:
--   MMFour: at Log VA blk
-- statement:
--   The MMFour construction uses the at Log VA blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMFour.lean#L92-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMFour.lean#L92-L108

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

theorem Formalism.L2.KerInert.MMFour.atLogVA_blk {r : ℕ} (v : Fin r → (D.what₂.Tau × Fin m' × Fin m → ℂ_[p]))
    (v₄ : Fin (n' * n * r) → (D.what₂.Tau × Fin N' × Fin N → ℂ_[p]))
    (hv₄ : ∀ P i I J k, v₄ (eIdx n' n r (P, i)) (blkIdx D eR eC I J k) = if P = (I, J) then v i k else 0)
    (I : Fin n') (J : Fin n) (k : D.what₂.Tau × Fin m' × Fin m) :
    atLogVA lam Λ C wq v₄ (blkIdx D eR eC I J k) =
      MvPowerSeries.rename (idxK r I J) (atLogVA lam Λ C wq v k) := by sorry
