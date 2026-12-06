-- Prove2me | Theorems.hex_38.hex_dc.Thm_P2M_GlobalTheory_ArchDualPair_trace_inclR__8086098756c5
-- name    : P2M_GlobalTheory_ArchDualPair_trace_inclR__8086098756c5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:58:46.580821+00:00
-- url     : https://prove2.me/theorems/38dc46f6-39f7-5d0a-8aa8-2035522bcac9
-- title:
--   P2 M Global Theory Arch Dual Pair trace incl R  8086098756c5: P2 M Global Theory Arch Dual Pair trace incl R  8086098756c5
-- statement:
--   The P2 M Global Theory Arch Dual Pair trace incl R  8086098756c5 construction uses the P2 M Global Theory Arch Dual Pair trace incl R  8086098756c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticTraceBasisExists.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticTraceBasisExists.lean#L16-L19

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_6c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticTraceBasisExists
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ArchDualPair
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_ArchDualPair_trace_inclR__8086098756c5 (e : E) : Algebra.trace (AF F) (AE F E) (inclR (F := F) (AF F) e) =
    algebraMap F (AF F) (Algebra.trace F E e) := by sorry

alias «GlobalTheory».«ArchDualPair».«trace_inclR'» := P2M_GlobalTheory_ArchDualPair_trace_inclR__8086098756c5
