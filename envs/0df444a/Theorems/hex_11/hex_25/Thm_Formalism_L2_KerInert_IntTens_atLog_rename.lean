-- Prove2me | Theorems.hex_11.hex_25.Thm_Formalism_L2_KerInert_IntTens_atLog_rename
-- name    : Formalism.L2.KerInert.IntTens.atLog_rename
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:38:33.318433+00:00
-- url     : https://prove2.me/theorems/11251532-8903-53fc-94da-733fbaa1dd3e
-- title:
--   Int Tens: at Log rename
-- statement:
--   The Int Tens construction uses the at Log rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntTens.lean#L440-L452
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntTens.lean#L440-L452

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_be.hex_0c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsIntTens
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_c7.hex_63.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KerJet
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_9b.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntTens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.IntTens
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
variable {D : D7} {N N' n n' m m' : ℕ} (eR : Fin N' ≃ Fin n' × Fin m') (eC : Fin N ≃ Fin n × Fin m)
variable {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (Λ : AddSubgroup ℂ)
  (C : WeierstrassCurve.VariableChange ℂ_[p]) (wq : PowerSeries ℂ_[p])

theorem Formalism.L2.KerInert.IntTens.atLog_rename {r : ℕ} (b : Fin r → Matrix (Fin m') (Fin m) D.host.E) (I : Fin n') (J : Fin n)
    (F : MvPowerSeries (D.what₂.Tau × Fin m' × Fin m) ℂ_[p]) :
    atLog D lam Λ C wq (bB (D := D) eR eC b) (MvPowerSeries.rename (blkIdx D eR eC I J) F) =
      MvPowerSeries.rename (idxK r I J) (atLog D lam Λ C wq b F) := by sorry
