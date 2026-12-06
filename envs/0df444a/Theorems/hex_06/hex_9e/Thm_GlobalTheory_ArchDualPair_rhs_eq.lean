-- Prove2me | Theorems.hex_06.hex_9e.Thm_GlobalTheory_ArchDualPair_rhs_eq
-- name    : GlobalTheory.ArchDualPair.rhs_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T21:08:42.150771+00:00
-- url     : https://prove2.me/theorems/069e2f36-ec96-56e0-9b6c-0bf148a5f836
-- title:
--   Arch Dual Pair: rhs eq
-- statement:
--   The Arch Dual Pair construction uses the rhs eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticTraceBasisExists.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticTraceBasisExists.lean#L45-L48

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_6c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticTraceBasisExists
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.ArchDualPair.rhs_eq {n d : ℕ} (t : E) (y : Fin n → E) (x' : Fin d → E) :
    Matrix.vecMulVec (inclR (F := F) (AF F) t • incV F y) (incV F x') = incM F (Matrix.vecMulVec (t • y) x') := by sorry
