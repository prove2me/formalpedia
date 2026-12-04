-- Prove2me | Theorems.hex_22.hex_9e.Thm_Formalism_L2_Ker_KS_not_dvd_form
-- name    : Formalism.L2.Ker.KS.not_dvd_form
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:16:50.603937+00:00
-- url     : https://prove2.me/theorems/229e8435-d59d-503b-b2bd-338fea0f3883
-- title:
--   KS: not dvd form
-- statement:
--   The KS construction uses the not dvd form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms/KapNon.lean#L34-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms/KapNon.lean#L34-L56

import Mathlib
import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_83.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_NsmulRelIdxMem
import Definitions.hex_85.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_QuasiPeriodConstUniqueOf
import Definitions.hex_c8.hex_62.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapNon
import Theorems.hex_3e.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_hst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS
variable {F : Type} [NormedField F] [IsUltrametricDist F]

theorem Formalism.L2.Ker.KS.not_dvd_form (p d : ℕ) [Fact p.Prime] (hpd : ¬ p ∣ d) (hJ : jacobiSym (-(d : ℤ)) p ≠ 1) {s t : ℤ} (hst : IsCoprime s t) :
    ¬ (p : ℤ) ∣ s ^ 2 + d * t ^ 2 := by sorry
