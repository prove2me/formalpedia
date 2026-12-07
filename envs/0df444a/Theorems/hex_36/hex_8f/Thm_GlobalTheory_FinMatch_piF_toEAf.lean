-- Prove2me | Theorems.hex_36.hex_8f.Thm_GlobalTheory_FinMatch_piF_toEAf
-- name    : GlobalTheory.FinMatch.piF_toEAf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:01:49.354256+00:00
-- url     : https://prove2.me/theorems/368f8110-e998-594f-ba90-7adc68e46c12
-- title:
--   Fin Match: pi F to EAf
-- statement:
--   The Fin Match construction uses the pi F to EAf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/FinMatchDefs.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/FinMatchDefs.lean#L32-L37

import Mathlib
import Definitions.hex_a9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsReading
import Definitions.hex_9b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPairLat
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_59.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnitCharTriangle
import Definitions.hex_43.hex_44.Def_Development_AutomorphicArithmetic_LocalEmbeddings_FinMatchDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum GlobalTheory.Grid GlobalTheory.ChainFr
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model piW)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinMatch
variable {D : D7}

theorem GlobalTheory.FinMatch.piF_toEAf {v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl D.host.F} (t : D.host.E →ₐ[D.host.F] Fv D.host.F v) (z : AE D) :
    piF t (toEAf D z) = piW t z := by sorry
