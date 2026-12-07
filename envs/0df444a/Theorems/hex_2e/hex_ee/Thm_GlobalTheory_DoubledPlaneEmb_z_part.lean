-- Prove2me | Theorems.hex_2e.hex_ee.Thm_GlobalTheory_DoubledPlaneEmb_z_part
-- name    : GlobalTheory.DoubledPlaneEmb.z_part
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:30:17.396877+00:00
-- url     : https://prove2.me/theorems/2eeed4ae-1bd9-5db5-af31-83c0142555bf
-- title:
--   Doubled Plane Emb: z part
-- statement:
--   The Doubled Plane Emb construction uses the z part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L520-L529
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L520-L529

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDblOf
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatBoundTuple
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixXChar
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.DoubledPlaneEmb
open Matrix
variable {A : Type} [CommRing A] {m k : Type} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
  {ι : Matrix m k A} {Q : Matrix k m A}

theorem GlobalTheory.DoubledPlaneEmb.z_part {d : Type} [Fintype d] (z : Matrix d m A) (x a b : m → A) :
    z * (fromRows (ι * Q + vecMulVec x a) (ι * Q + vecMulVec x b))ᵀ =
      z * Qᵀ * (fromRows 1 1 : Matrix (k ⊕ k) k A)ᵀ * (fromBlocks ι 0 0 ι)ᵀ +
        (vecMulVec (z *ᵥ a) (Sum.elim x 0) + vecMulVec (z *ᵥ b) (Sum.elim 0 x)) := by sorry
