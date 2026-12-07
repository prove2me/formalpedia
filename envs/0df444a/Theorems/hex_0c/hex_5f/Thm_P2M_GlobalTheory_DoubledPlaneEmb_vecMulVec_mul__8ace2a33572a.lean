-- Prove2me | Theorems.hex_0c.hex_5f.Thm_P2M_GlobalTheory_DoubledPlaneEmb_vecMulVec_mul__8ace2a33572a
-- name    : P2M_GlobalTheory_DoubledPlaneEmb_vecMulVec_mul__8ace2a33572a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:26:30.765478+00:00
-- url     : https://prove2.me/theorems/0c5f75f8-c031-53f9-b3dd-8e62e048f809
-- title:
--   P2 M Global Theory Doubled Plane Emb vec Mul Vec mul  8ace2a33572a: P2 M Global Theory Doubled Plane Emb vec Mul Vec mul  8ace2a33572a
-- statement:
--   The P2 M Global Theory Doubled Plane Emb vec Mul Vec mul  8ace2a33572a construction uses the P2 M Global Theory Doubled Plane Emb vec Mul Vec mul  8ace2a33572a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L376-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L376-L378

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDblOf
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatBoundTuple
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

theorem P2M_GlobalTheory_DoubledPlaneEmb_vecMulVec_mul__8ace2a33572a {a b : Type} [Fintype b] (u : a → A) (v : b → A) (M : Matrix b k A) :
    vecMulVec u v * M = vecMulVec u (v ᵥ* M) := by sorry

alias «GlobalTheory».«DoubledPlaneEmb».«vecMulVec_mul'» := P2M_GlobalTheory_DoubledPlaneEmb_vecMulVec_mul__8ace2a33572a
