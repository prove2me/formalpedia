-- Prove2me | Theorems.hex_30.hex_aa.Thm_P2M_GlobalTheory_LeviK_map_mul__db706980a005
-- name    : P2M_GlobalTheory_LeviK_map_mul__db706980a005
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:26:10.307485+00:00
-- url     : https://prove2.me/theorems/30aa8ad2-c49f-50f2-ade7-46af9742d158
-- title:
--   P2 M Global Theory Levi K map mul  db706980a005: P2 M Global Theory Levi K map mul  db706980a005
-- statement:
--   The P2 M Global Theory Levi K map mul  db706980a005 construction uses the P2 M Global Theory Levi K map mul  db706980a005 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviMaximalCompactExists.lean#L99-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviMaximalCompactExists.lean#L99-L100

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_13.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMaximalCompactExists
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.LeviK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {R : Type} [CommRing R] (c : R →+* R) {d d₁ : ℕ}

theorem P2M_GlobalTheory_LeviK_map_mul__db706980a005 {a b e : ℕ} (A : Matrix (Fin a) (Fin b) R) (C : Matrix (Fin b) (Fin e) R) : (A * C).map c = A.map c * C.map c := by sorry

alias «GlobalTheory».«LeviK».«map_mul'» := P2M_GlobalTheory_LeviK_map_mul__db706980a005
