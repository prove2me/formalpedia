-- Prove2me | Theorems.hex_28.hex_06.Thm_P2M_GlobalTheory_DoubledPlaneEmb_zero_map___a4bf060d3214
-- name    : P2M_GlobalTheory_DoubledPlaneEmb_zero_map___a4bf060d3214
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:18:11.072739+00:00
-- url     : https://prove2.me/theorems/280679a7-4dbf-5744-9c30-7bdbca99daa3
-- title:
--   P2 M Global Theory Doubled Plane Emb zero map   a4bf060d3214: P2 M Global Theory Doubled Plane Emb zero map   a4bf060d3214
-- statement:
--   The P2 M Global Theory Doubled Plane Emb zero map   a4bf060d3214 construction uses the P2 M Global Theory Doubled Plane Emb zero map   a4bf060d3214 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L238-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L238-L238

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDblOf
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatBoundTuple
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
variable {F E : Type} [Field F] [Field E] [Algebra F E] [CharZero E] {σ : E →ₐ[F] E} {n n₁ : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {J₁ : Matrix (Fin n₁) (Fin n₁) E} {ι : Matrix (Fin n) (Fin n₁) E} {x y : Fin n → E}

theorem P2M_GlobalTheory_DoubledPlaneEmb_zero_map___a4bf060d3214 {a b : Type} : (0 : Matrix a b E).map σ = 0 := by sorry

alias «GlobalTheory».«DoubledPlaneEmb».«zero_map_σ» := P2M_GlobalTheory_DoubledPlaneEmb_zero_map___a4bf060d3214
