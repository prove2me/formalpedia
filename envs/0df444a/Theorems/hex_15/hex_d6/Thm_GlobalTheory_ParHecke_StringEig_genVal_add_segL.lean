-- Prove2me | Theorems.hex_15.hex_d6.Thm_GlobalTheory_ParHecke_StringEig_genVal_add_segL
-- name    : GlobalTheory.ParHecke.StringEig.genVal_add_segL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:46:03.441799+00:00
-- url     : https://prove2.me/theorems/15d64d11-f84c-5868-8da9-0ebae16c65aa
-- title:
--   String Eig: gen Val add seg L
-- statement:
--   The String Eig construction uses the gen Val add seg L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/GenValAddSegL.lean#L28-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/GenValAddSegL.lean#L28-L82

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_e5.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeEsymmScaledMultisetAddSegment
import Definitions.hex_da.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFinsetIntegral
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
import Definitions.hex_c9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GenValAddSegL
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_9b.hex_06.Thm_GlobalTheory_ChainOnto_esymm_add_C
import Theorems.hex_57.hex_b5.Thm_GlobalTheory_ChainOnto_esymm_eq_zero_of_lt
import Theorems.hex_e6.hex_78.Thm_GlobalTheory_ChainOnto_esymm_map_mul_C
import Theorems.hex_bb.hex_9b.Thm_GlobalTheory_ChainOnto_esymm_string
import Theorems.hex_98.hex_86.Thm_GlobalTheory_ChainOnto_natCast_cpow_half
import Theorems.hex_37.hex_d9.Thm_GlobalTheory_ChainOnto_sqrt_sq_C
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.ParHecke GlobalTheory.ParHecke.StringEig
open GlobalTheory.ChainOnto (esymm_add_C esymm_map_mul_C esymm_string esymm_eq_zero_of_lt sqrt_sq_C natCast_cpow_half)

theorem GlobalTheory.ParHecke.StringEig.genVal_add_segL : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ϖ : kˣ), valuation k (ϖ : k) = uniformizer k → ∀ (r N t n₀ : ℕ) (B : Multiset ℂˣ) (zS zT : ℂˣ), B.card = N → n₀ ≤ N + t → genVal (resCard k) r (N + t) (B.map (· * (zS * zT⁻¹)) + segL ϖ zS t) n₀ = (zS : ℂ) ^ n₀ * ((Real.sqrt (resCard k) : ℝ) : ℂ) ^ (n₀ * (r + N)) * ∑ n ∈ Finset.range (N + 1), (if n ≤ n₀ then ((resCard k ^ (n * (t - (n₀ - n))) * Formalism.L2.Col.gaussBin (resCard k) t (n₀ - n) : ℕ) : ℂ) else 0) * (((zT : ℂ) ^ n * ((Real.sqrt (resCard k) : ℝ) : ℂ) ^ (n * (r + N + t)))⁻¹ * genVal (resCard k) r N B n) := by sorry
