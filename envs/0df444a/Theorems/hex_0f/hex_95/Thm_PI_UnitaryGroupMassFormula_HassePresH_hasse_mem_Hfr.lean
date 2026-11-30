-- Prove2me | Theorems.hex_0f.hex_95.Thm_PI_UnitaryGroupMassFormula_HassePresH_hasse_mem_Hfr
-- name    : PI.UnitaryGroupMassFormula.HassePresH.hasse_mem_Hfr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:03:09.440344+00:00
-- url     : https://prove2.me/theorems/0f95b9fb-d5ed-52b2-8a93-fd6b2227130d
-- title:
--   Hasse Pres H: hasse mem Hfr
-- statement:
--   The Hasse Pres H construction uses the hasse mem Hfr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HasseDerivativeFiltration/HasseMemHfr.lean#L42-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HasseDerivativeFiltration/HasseMemHfr.lean#L42-L67

import Definitions.hex_53.hex_58.Def_Formalism_PeriodIntegrals_HassePresH
import Definitions.hex_55.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseDerivativeFiltration_HasseMemHfr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HassePresH
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j)
  (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)

theorem PI.UnitaryGroupMassFormula.HassePresH.hasse_mem_Hfr (u : WeightFamilies.Wt D j) (β : Idx D j N →₀ ℕ) :
    ∀ y : Lw X la w, y ∈ Hfr X la w u → hasse X la w β y ∈ Hfr X la w u := by sorry
