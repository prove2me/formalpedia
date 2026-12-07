-- Prove2me | Theorems.hex_3a.hex_b0.Thm_GlobalTheory_SchrCyclic_eq_one_of_pow_near
-- name    : GlobalTheory.SchrCyclic.eq_one_of_pow_near
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:55:37.264654+00:00
-- url     : https://prove2.me/theorems/3ab0d871-6373-5718-abe8-e4313dacd296
-- title:
--   Schr Cyclic: eq one of pow near
-- statement:
--   The Schr Cyclic construction uses the eq one of pow near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalSpanTranslatesOfNonzeroSchwartz.lean#L127-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalSpanTranslatesOfNonzeroSchwartz.lean#L127-L144

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
import Definitions.hex_81.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSpanTranslatesOfNonzeroSchwartz
import Theorems.hex_18.hex_7b.Thm_GlobalTheory_CuspRep_eq_one_of_pow_near
import Theorems.hex_43.hex_bb.Thm_GlobalTheory_Published_SvN_eq_one_of_pow_near

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SchrCyclic
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.SchrCyclic.eq_one_of_pow_near {u : ℂ} (hu : ∀ n : ℕ, ‖u ^ n - 1‖ < 1 / 2) : u = 1 := by sorry
