-- Prove2me | Theorems.hex_02.hex_cd.Thm_UpperTheory_eventually_map_mem_maximalCompactGL
-- name    : UpperTheory.eventually_map_mem_maximalCompactGL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:45:00.30517+00:00
-- url     : https://prove2.me/theorems/02cd20da-f641-590d-9783-ad9981a692c3
-- title:
--   Upper Theory: eventually map mem maximal Compact GL
-- statement:
--   The Upper Theory construction uses the eventually map mem maximal Compact GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/UnitaryInvolutions/EventuallyMapMemMaximalCompactGL.lean#L39-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/UnitaryInvolutions/EventuallyMapMemMaximalCompactGL.lean#L39-L54

import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_62.hex_56.Def_Development_AutomorphicArithmetic_UnitaryInvolutions_EventuallyMapMemMaximalCompactGL
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct

theorem UpperTheory.eventually_map_mem_maximalCompactGL :
    ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (δ : GL (Fin n) E), ∀ᶠ w : Pl E in cofinite,
        GeneralLinearGroup.map (algebraMap E (w.adicCompletion E)) δ ∈ GlobalTheory.LFun.KGL w n := by sorry
