-- Prove2me | Theorems.hex_04.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_StabilizerLevi_proof_35a9289cdb94
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_StabilizerLevi_proof_35a9289cdb94
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T06:49:38.306775+00:00
-- url     : https://prove2.me/theorems/046cb7dc-2ca8-5215-935e-e262bffc21f9
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Stabilizer Levi proof 35a9289cdb94: P2 M Ground Theory Heights  Heights Finite Covolume Stabilizer Levi proof 35a9289cdb94
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Stabilizer Levi proof 35a9289cdb94 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Stabilizer Levi proof 35a9289cdb94 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PStabilizerLevi.lean#L171-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PStabilizerLevi.lean#L171-L218

import Mathlib
import Definitions.hex_e8.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PStabilizerLeviPlaces
import Definitions.hex_25.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PStabilizerLevi
import Theorems.hex_db.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ComplementExtension_proof_b489f5d0bce6
import Theorems.hex_4b.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_GramAtData_proof_6f69e474274d
import Theorems.hex_9d.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermAtPlace_proof_4b36a3148377

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField GroundTheory.Automorphic Module Matrix Topology
noncomputable section
set_option linter.unusedSectionVars false
open StabilizerLevi
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_StabilizerLevi_proof_35a9289cdb94 (h : HermitianForm F E W) (v : Basis ι E W) :
    StabilizerLevi.Statement h v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«StabilizerLevi».«proof» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_StabilizerLevi_proof_35a9289cdb94
