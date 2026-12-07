-- Prove2me | Theorems.hex_23.hex_77.Thm_GlobalTheory_LeviIdeleHom_levi_matrix_mulVec_first_vector
-- name    : GlobalTheory.LeviIdeleHom.levi_matrix_mulVec_first_vector
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:11:53.230918+00:00
-- url     : https://prove2.me/theorems/2377cbd7-ec86-57c9-9598-dc2317ab93ba
-- title:
--   Levi Idele Hom: levi matrix mul Vec first vector
-- statement:
--   The Levi Idele Hom construction uses the levi matrix mul Vec first vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLeviIdeleHomExists.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLeviIdeleHomExists.lean#L37-L40

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_80.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeviIdeleHomExists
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
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviIdeleHom
open Matrix
variable {R : Type*} [CommRing R] {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
variable {x y a b : n → R}

theorem GlobalTheory.LeviIdeleHom.levi_matrix_mulVec_first_vector (hax : a ⬝ᵥ x = 1) (hbx : b ⬝ᵥ x = 0) (t s : R) : levM x y a b t s *ᵥ x = t • x := by sorry
