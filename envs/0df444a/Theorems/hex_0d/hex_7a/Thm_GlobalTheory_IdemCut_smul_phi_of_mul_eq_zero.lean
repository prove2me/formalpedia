-- Prove2me | Theorems.hex_0d.hex_7a.Thm_GlobalTheory_IdemCut_smul_phi_of_mul_eq_zero
-- name    : GlobalTheory.IdemCut.smul_phi_of_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:56:24.785878+00:00
-- url     : https://prove2.me/theorems/0d7a5de4-ca46-5ad7-9fd7-34b9fb62f130
-- title:
--   Idem Cut: smul phi of mul eq zero
-- statement:
--   The Idem Cut construction uses the smul phi of mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IdempotentCutUnitaryPointStabilizesLattices.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IdempotentCutUnitaryPointStabilizesLattices.lean#L22-L24

import Mathlib
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
import Definitions.hex_ab.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAdelicUnitaryProdLocalPointsMulLatticeStab
import Definitions.hex_eb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentCutUnitaryPointStabilizesLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.FinDecomp
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.IdemCut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.IdemCut.smul_phi_of_mul_eq_zero {a e : AF F} (h : a * e = 0) (M : Matrix (Fin n) (Fin n) (AE F E)) :
    a • phi e M = a • (1 : Matrix (Fin n) (Fin n) (AE F E)) := by sorry
