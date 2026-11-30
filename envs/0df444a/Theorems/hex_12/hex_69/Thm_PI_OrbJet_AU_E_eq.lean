-- Prove2me | Theorems.hex_12.hex_69.Thm_PI_OrbJet_AU_E_eq
-- name    : PI.OrbJet.AU.E_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:47:44.553136+00:00
-- url     : https://prove2.me/theorems/126908db-6c03-5cb6-be8e-4950960a4095
-- title:
--   AU: E eq
-- statement:
--   The AU construction uses the E eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetDegreeBound/ProdMonomialOne.lean#L89-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetDegreeBound/ProdMonomialOne.lean#L89-L119

import Definitions.hex_5e.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_JetTdegEqDegree
import Definitions.hex_7a.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_ProdMonomialOne
import Theorems.hex_32.hex_05.Thm_PI_OrbShared_Tri_IsTri_constantCoeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.OrbJet PI.OrbJet.AU
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries Finsupp PI.OrbJet PI.OrbJet.OrbW PI.OrbShared
variable (D : D7) (p : ℕ) [Fact p.Prime]

theorem PI.OrbJet.AU.E_eq {N0 N1 : ℕ} (R : Finset (Pl D)) (sg : Pl D → ℂ_[p])
    (be : Pl D → MvPowerSeries (ZMod (nP D p)) ℂ_[p]) (hcc : ∀ r ∈ R, constantCoeff (be r) = 0) :
    subst (logPl D p (β := Fin N0 × Fin N1)) (OJ.expS ℂ_[p] (beAll D p R sg be)) =
      ∏ r ∈ R, rename (pE D p r (Fin N0 × Fin N1)) (Eorb D p (N0 := N0) (N1 := N1) (sg r) (be r)) := by sorry
