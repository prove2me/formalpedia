-- Prove2me | Theorems.hex_48.hex_82.Thm_Formalism_L2_KerInert_be_props_at
-- name    : Formalism.L2.KerInert.be_props_at
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:26:57.955582+00:00
-- url     : https://prove2.me/theorems/4882ff98-ff28-5718-b696-93b2eeaf5981
-- title:
--   Ker Inert: be props at
-- statement:
--   The Ker Inert construction uses the be props at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/BeProp.lean#L96-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/BeProp.lean#L96-L184

import Definitions.hex_e8.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementBe
import Definitions.hex_28.hex_36.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSv
import Definitions.hex_69.hex_ff.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWHolds
import Definitions.hex_89.hex_97.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_BeProp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open MvPowerSeries Formalism.MainNotions.GL3Theta Formalism.L2.G.Pend Formalism.MainNotions.J
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.L2.KerInert.be_props_at (D : Formalism.BasicNotions.D7) (g : G1 p) (hLT : LTIso g) (hOk : g.Ok) (h2 : p ≠ 2) (hin : InertK D p)
    (hM : ModelOverW g.lam g.abelian₂ g.C) (hB : BeWAt D g) :
    (∀ n : Fin 2 →₀ ℕ, coeff n (beLT hLT) ≠ 0 → 1 ≤ n 0 ∧ 1 ≤ n 1) ∧
    Formalism.MainNotions.FormalGroupSystem.Simeq p (Formalism.MainNotions.FormalGroupSystem.sub2 p (beLT hLT) (MvPowerSeries.X 0 + MvPowerSeries.X 1) (MvPowerSeries.X 2) -
              Formalism.MainNotions.FormalGroupSystem.sub2 p (beLT hLT) (MvPowerSeries.X 0) (MvPowerSeries.X 2) -
              Formalism.MainNotions.FormalGroupSystem.sub2 p (beLT hLT) (MvPowerSeries.X 1) (MvPowerSeries.X 2))
      (0 : MvPowerSeries (Fin 3) (K0 p)) ∧
    Formalism.MainNotions.FormalGroupSystem.Simeq p (Formalism.MainNotions.FormalGroupSystem.sub2 p (beLT hLT) (MvPowerSeries.X 0) (MvPowerSeries.X 1 + MvPowerSeries.X 2) -
              Formalism.MainNotions.FormalGroupSystem.sub2 p (beLT hLT) (MvPowerSeries.X 0) (MvPowerSeries.X 1) -
              Formalism.MainNotions.FormalGroupSystem.sub2 p (beLT hLT) (MvPowerSeries.X 0) (MvPowerSeries.X 2))
      (0 : MvPowerSeries (Fin 3) (K0 p)) ∧
    ∀ α : WW p, (Formalism.MainNotions.FormalGroupSystem.sigW p)^[2] α = α →
      Formalism.MainNotions.FormalGroupSystem.Simeq p
        (Formalism.MainNotions.FormalGroupSystem.sub2 p (beLT hLT) (C (algebraMap (WW p) (K0 p) α) * MvPowerSeries.X (0 : Fin 2)) (MvPowerSeries.X 1))
        (Formalism.MainNotions.FormalGroupSystem.sub2 p (beLT hLT) (MvPowerSeries.X 0)
          (C (algebraMap (WW p) (K0 p) (Formalism.MainNotions.FormalGroupSystem.sigW p α)) * MvPowerSeries.X 1)) := by sorry
