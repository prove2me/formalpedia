-- Prove2me | Theorems.hex_39.hex_e1.Thm_GlobalTheory_JetIntegral_sz_pow
-- name    : GlobalTheory.JetIntegral.sz_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:16:27.508244+00:00
-- url     : https://prove2.me/theorems/39e136da-3726-5e05-bed1-6b2c0b77a778
-- title:
--   Jet Integral: sz pow
-- statement:
--   The Jet Integral construction uses the sz pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicValNonneg.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicValNonneg.lean#L32-L39

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_db.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPeriodConstantEqOfCardCmType
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicValNonneg
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsClassZetaVals c_vp cE_vp a0)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum iterD)
open GlobalTheory GlobalTheory.JetIntegral
variable {l : ℕ} [Fact l.Prime] {lam : algebraicClosure ℚ ℂ →+* ℂ_[l]}

theorem GlobalTheory.JetIntegral.sz_pow {r : ℝ} {x : ℂ} (hx : Sz l lam r x) (n : ℕ) : Sz l lam ((n : ℝ) * r) (x ^ n) := by sorry
