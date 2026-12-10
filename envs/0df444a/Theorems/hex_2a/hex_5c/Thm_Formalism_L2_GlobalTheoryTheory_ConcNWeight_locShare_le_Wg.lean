-- Prove2me | Theorems.hex_2a.hex_5c.Thm_Formalism_L2_GlobalTheoryTheory_ConcNWeight_locShare_le_Wg
-- name    : Formalism.L2.GlobalTheoryTheory.ConcNWeight.locShare_le_Wg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T18:01:44.471114+00:00
-- url     : https://prove2.me/theorems/2a5c3892-a7c6-5f69-a226-e6c44eec9457
-- title:
--   Conc NWeight: loc Share le Wg
-- statement:
--   The Conc NWeight construction uses the loc Share le Wg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNWeight.lean#L238-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNWeight.lean#L238-L341

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_4a.hex_0a.Def_Formalism_PadicSubsetSums_StableGradedCounts_PropertyWOfEstimates
import Definitions.hex_e8.hex_f4.Def_Formalism_PadicSubsetSums_StableGradedCounts_LocalEstimateIVOfTypeSetWeight
import Definitions.hex_c8.hex_0c.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ConcNWeight
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Formalism.L2.GlobalTheoryTheory.ConcN
attribute [local instance] Formalism.L2.GlobalTheoryTheory.ConcNWeight.factG
attribute [local instance] Formalism.L2.GlobalTheoryTheory.ConcNWeight.neZeroG
variable {D : D7}

theorem Formalism.L2.GlobalTheoryTheory.ConcNWeight.locShare_le_Wg (A : AllRows D) (hL : admLq D) (hA : TieAdmG D) (hR : RangeW D) (hV : TieVecW A)
    (k : Fin 2) (S : Finset (Tup D k)) (hS : ∀ t ∈ S, ¬ goodAt D k t) :
    locShare D A.eVec k S ≤ Wg D.R.f D.R.m D.R.r (D.host.g k) D.host.q D.host.d := by sorry
