-- Prove2me | Theorems.hex_04.hex_51.Thm_P2M_GlobalTheory_DoubledPlaneEmb_incM_transpose__580a5573f737
-- name    : P2M_GlobalTheory_DoubledPlaneEmb_incM_transpose__580a5573f737
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:26:18.164956+00:00
-- url     : https://prove2.me/theorems/04515ef0-e9aa-56c4-b287-c10052614a78
-- title:
--   P2 M Global Theory Doubled Plane Emb inc M transpose  580a5573f737: P2 M Global Theory Doubled Plane Emb inc M transpose  580a5573f737
-- statement:
--   The P2 M Global Theory Doubled Plane Emb inc M transpose  580a5573f737 construction uses the P2 M Global Theory Doubled Plane Emb inc M transpose  580a5573f737 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L451-L451
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L451-L451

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

theorem P2M_GlobalTheory_DoubledPlaneEmb_incM_transpose__580a5573f737 {a b : Type} (M : Matrix a b E) : incM F Mᵀ = (incM F M)ᵀ := by sorry

alias «GlobalTheory».«DoubledPlaneEmb».«incM_transpose'» := P2M_GlobalTheory_DoubledPlaneEmb_incM_transpose__580a5573f737
