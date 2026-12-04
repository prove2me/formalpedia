-- Prove2me | Theorems.hex_33.hex_a4.Thm_Formalism_L2_KerInert_PullbackComparison_coe_prodQ
-- name    : Formalism.L2.KerInert.PullbackComparison.coe_prodQ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:48:10.961622+00:00
-- url     : https://prove2.me/theorems/33a478f5-244e-5997-b47e-b24db4b29287
-- title:
--   Pullback Comparison: coe prod Q
-- statement:
--   The Pullback Comparison construction uses the coe prod Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L228-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L228-L235

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Classical
variable (D : D7) {N N' : ℕ}

theorem Formalism.L2.KerInert.PullbackComparison.coe_prodQ {σ : Type*} {R : Type*} [CommSemiring R] (Q : σ → MvPolynomial σ R) (d : σ →₀ ℕ) :
    (d.prod fun s e => ((Q s : MvPolynomial σ R) : MvPowerSeries σ R) ^ e) =
      ((d.prod fun s e => Q s ^ e : MvPolynomial σ R) : MvPowerSeries σ R) := by sorry
