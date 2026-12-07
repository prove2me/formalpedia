-- Prove2me | Theorems.hex_13.hex_ef.Thm_GlobalTheory_LeviIdeleHom_levM_mulVec_y
-- name    : GlobalTheory.LeviIdeleHom.levM_mulVec_y
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:11:44.608487+00:00
-- url     : https://prove2.me/theorems/13ef137c-d40b-5f13-b628-1ce17bd5f18d
-- title:
--   Levi Idele Hom: lev M mul Vec y
-- statement:
--   The Levi Idele Hom construction uses the lev M mul Vec y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLeviIdeleHomExists.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLeviIdeleHomExists.lean#L42-L45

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

theorem GlobalTheory.LeviIdeleHom.levM_mulVec_y (hay : a ⬝ᵥ y = 0) (hby : b ⬝ᵥ y = 1) (t s : R) : levM x y a b t s *ᵥ y = s • y := by sorry
