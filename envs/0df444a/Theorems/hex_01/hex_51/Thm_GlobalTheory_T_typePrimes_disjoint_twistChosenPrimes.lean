-- Prove2me | Theorems.hex_01.hex_51.Thm_GlobalTheory_T_typePrimes_disjoint_twistChosenPrimes
-- name    : GlobalTheory.T.typePrimes_disjoint_twistChosenPrimes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:16:24.005525+00:00
-- url     : https://prove2.me/theorems/0151508c-e93a-51e1-b006-745cc9ef46bf
-- title:
--   T: type Primes disjoint twist Chosen Primes
-- statement:
--   The T construction uses the type Primes disjoint twist Chosen Primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TypePrimesDisjointTwistChosenPrimesStatement.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TypePrimesDisjointTwistChosenPrimesStatement.lean#L15-L17

import Mathlib
import Definitions.hex_25.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypePrimesDisjointTwistChosenPrimes
import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_c2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NVNeZero
import Definitions.hex_5c.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeColPts
import Definitions.hex_a3.hex_25.Def_Formalism_LocalToGlobal_Columns_InputsGenus
import Definitions.hex_e0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypePrimesDisjointTwistChosenPrimesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.typePrimes_disjoint_twistChosenPrimes : ∀ (X : Stages) (px : PreX X.B.toPre) (I : Col2.ColIn X.B px) (U : Set I.ι) (L : Formalism.IndefR.Links.LevCh X.toD7 (TupU I U)),
    I.Ok → ValsIn I → LevOf X I U L → ∀ t : TupU I U, Disjoint (X.B.primes px).vGs (Formalism.L2.Col.QE I.sel t.1) := by sorry
