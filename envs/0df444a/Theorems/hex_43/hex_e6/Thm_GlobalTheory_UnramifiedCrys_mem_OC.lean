-- Prove2me | Theorems.hex_43.hex_e6.Thm_GlobalTheory_UnramifiedCrys_mem_OC
-- name    : GlobalTheory.UnramifiedCrys.mem_OC
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:04:18.486749+00:00
-- url     : https://prove2.me/theorems/43e6fd28-1b94-5e4c-bdc9-f62e29f5bdcf
-- title:
--   Unramified Crys: mem OC
-- statement:
--   The Unramified Crys construction uses the mem OC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormSubLtOneOfFix.lean#L273-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormSubLtOneOfFix.lean#L273-L273

import Mathlib
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_8c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemWpNormSubLtOne
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfFix
import Theorems.hex_07.hex_81.Thm_GlobalTheory_RingBasics_mem_OC
import Theorems.hex_12.hex_3b.Thm_IntegralComplexMem_Bridge_RingBasics_mem_OC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.UnramifiedCrys
variable {l : ℕ} [hl : Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)

theorem GlobalTheory.UnramifiedCrys.mem_OC {x : ℂ_[l]} : x ∈ PadicComplexInt l ↔ ‖x‖ ≤ 1 := by sorry
