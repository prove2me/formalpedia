-- Prove2me | Theorems.hex_0b.hex_db.Thm_P2M_GlobalTheory_DoubledPlaneEmb_incM_add__c91945c57d3c
-- name    : P2M_GlobalTheory_DoubledPlaneEmb_incM_add__c91945c57d3c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:26:56.895265+00:00
-- url     : https://prove2.me/theorems/0bdb2bd9-e38b-576d-84d8-ab4af5fd9c8f
-- title:
--   P2 M Global Theory Doubled Plane Emb inc M add  c91945c57d3c: P2 M Global Theory Doubled Plane Emb inc M add  c91945c57d3c
-- statement:
--   The P2 M Global Theory Doubled Plane Emb inc M add  c91945c57d3c construction uses the P2 M Global Theory Doubled Plane Emb inc M add  c91945c57d3c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L442-L442
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L442-L442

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_DoubledPlaneEmb_incM_add__c91945c57d3c {a b : Type} (M N : Matrix a b E) : incM F (M + N) = incM F M + incM F N := by sorry

alias «GlobalTheory».«DoubledPlaneEmb».«incM_add'» := P2M_GlobalTheory_DoubledPlaneEmb_incM_add__c91945c57d3c
