-- Prove2me | Theorems.hex_41.hex_38.Thm_GlobalTheory_StdCharUnique_traceInf_algebraMap
-- name    : GlobalTheory.StdCharUnique.traceInf_algebraMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T07:58:19.094942+00:00
-- url     : https://prove2.me/theorems/41385847-bd87-5562-a5f1-4fb4a9cef56c
-- title:
--   Std Char Unique: trace Inf algebra Map
-- statement:
--   The Std Char Unique construction uses the trace Inf algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsUniqueIsStandardAdeleCharUnramifiedCMBase.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsUniqueIsStandardAdeleCharUnramifiedCMBase.lean#L42-L47

import Mathlib
import Definitions.hex_c9.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDualIndex
import Definitions.hex_bc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueIsStdChar
import Definitions.hex_8c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueIsStandardAdeleCharUnramifiedCMBase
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
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex
open GlobalTheory GlobalTheory.StdCharUnique
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.StdCharUnique.traceInf_algebraMap (x : F) :
    traceInf F (algebraMap F (Ainf F) x) = ((Algebra.trace ℚ F x : ℚ) : ℝ) := by sorry
