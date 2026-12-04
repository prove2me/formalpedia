-- Prove2me | Theorems.hex_06.hex_ea.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_atLogV_change
-- name    : Formalism.L2.KerInert.ThetaInverseLemmas.atLogV_change
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:20:14.289561+00:00
-- url     : https://prove2.me/theorems/06eadefc-3cd4-563c-b18e-56c48eb6b33e
-- title:
--   Theta Inverse Lemmas: at Log V change
-- statement:
--   The Theta Inverse Lemmas construction uses the at Log V change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/UnitSubstOfLoc.lean#L367-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/UnitSubstOfLoc.lean#L367-L397

import Definitions.hex_4c.hex_6c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMInv
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_74.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpDict
import Definitions.hex_f5.hex_d1.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_UnitSubstOfLoc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism.L2.KerInert.ThetaInverseLemmas
open Formalism.MainNotions.GL3Theta Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA IntegralOrthonormalChange
open scoped Matrix
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])

theorem Formalism.L2.KerInert.ThetaInverseLemmas.atLogV_change {N N' r : ℕ} (Λ : AddSubgroup ℂ) (C : WeierstrassCurve.VariableChange ℂ_[p])
    (wq : PowerSeries ℂ_[p]) (v v' : Fin r → (D.what₂.Tau × Fin N' × Fin N → ℂ_[p]))
    (P : Matrix (Fin r) (Fin r) ℂ_[p]) (hvP : ∀ i k, v' i k = ∑ j, P i j * v j k)
    (S : Fin r → MvPowerSeries (Fin r) ℂ_[p]) (hS0 : ∀ i, MvPowerSeries.constantCoeff (S i) = 0)
    (hSl : ∀ j, PowerSeries.subst (S j) (flog (C • wModel lam Λ) wq) =
      ∑ i, algebraMap ℂ_[p] (MvPowerSeries (Fin r) ℂ_[p]) (P i j) *
        PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin r) ℂ_[p]) (flog (C • wModel lam Λ) wq))
    (F : MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]) :
    atLogV D lam Λ C wq v' F = MvPowerSeries.subst S (atLogV D lam Λ C wq v F) := by sorry
