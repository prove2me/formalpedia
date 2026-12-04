-- Prove2me | Theorems.hex_31.hex_37.Thm_Formalism_L2_SG_Pf_Cnt_R3_exists_loc_gen
-- name    : Formalism.L2.SG.Pf.Cnt.R3.exists_loc_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:00:26.618949+00:00
-- url     : https://prove2.me/theorems/313730d3-bc57-5fe0-845e-f51d85f5b086
-- title:
--   R3: exists loc gen
-- statement:
--   The R3 construction uses the exists loc gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/MemInvCoeIdeal.lean#L34-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/MemInvCoeIdeal.lean#L34-L72

import Definitions.hex_bb.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_StepsR
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_9c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfLocalDiscriminant
import Definitions.hex_2e.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresInt
import Definitions.hex_5a.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodRDet
import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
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
open NumberField Module IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [Field K] [NumberField K]

theorem Formalism.L2.SG.Pf.Cnt.R3.exists_loc_gen {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) (P : Ideal (𝓞 K)) [hP : P.IsPrime] :
    ∃ c : K, c ≠ 0 ∧
      (∀ x ∈ ((J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K))⁻¹,
        ∃ o : 𝓞 K, x = algebraMap (𝓞 K) K o * c) ∧
      ∃ s : 𝓞 K, s ∉ P ∧
        algebraMap (𝓞 K) K s * c ∈ ((J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K))⁻¹ := by sorry
