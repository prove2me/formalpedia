-- Prove2me | Theorems.hex_2a.hex_c9.Thm_P2M_GlobalTheory_DoubledPlaneEmb_one_map___d76adfb7ecb4
-- name    : P2M_GlobalTheory_DoubledPlaneEmb_one_map___d76adfb7ecb4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:26:25.953494+00:00
-- url     : https://prove2.me/theorems/2ac9964c-699f-51eb-9be9-e7b0628433ea
-- title:
--   P2 M Global Theory Doubled Plane Emb one map   d76adfb7ecb4: P2 M Global Theory Doubled Plane Emb one map   d76adfb7ecb4
-- statement:
--   The P2 M Global Theory Doubled Plane Emb one map   d76adfb7ecb4 construction uses the P2 M Global Theory Doubled Plane Emb one map   d76adfb7ecb4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L240-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundTuple.lean#L240-L241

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

theorem P2M_GlobalTheory_DoubledPlaneEmb_one_map___d76adfb7ecb4 {a : Type} [DecidableEq a] : (1 : Matrix a a E).map σ = 1 := by sorry

alias «GlobalTheory».«DoubledPlaneEmb».«one_map_σ» := P2M_GlobalTheory_DoubledPlaneEmb_one_map___d76adfb7ecb4
