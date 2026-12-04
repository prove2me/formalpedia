-- Prove2me | Theorems.hex_1d.hex_d4.Thm_GlobalTheory_LiftCentral_mul_vmv
-- name    : GlobalTheory.LiftCentral.mul_vmv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:24:26.235892+00:00
-- url     : https://prove2.me/theorems/1dd4e9af-5930-5e9c-8557-f4544482b6e3
-- title:
--   Lift Central: mul vmv
-- statement:
--   The Lift Central construction uses the mul vmv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalHeisenbergCenterExists.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalHeisenbergCenterExists.lean#L26-L30

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_f1.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalHeisenbergCenterExists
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
open GlobalTheory GlobalTheory.LiftCentral
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.LiftCentral.mul_vmv (a b : n → R) (M : Matrix n n R) :
    M * Matrix.vecMulVec a b = Matrix.vecMulVec (M *ᵥ a) b := by sorry
