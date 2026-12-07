-- Prove2me | Theorems.hex_30.hex_2b.Thm_GlobalTheory_IntegralAE_mulVec_eq_of_loc
-- name    : GlobalTheory.IntegralAE.mulVec_eq_of_loc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:53:49.706747+00:00
-- url     : https://prove2.me/theorems/302be9d9-dac1-552e-8a17-54b8dedfe0f3
-- title:
--   Integral AE: mul Vec eq of loc
-- statement:
--   The Integral AE construction uses the mul Vec eq of loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyMemMaximalCompact.lean#L114-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyMemMaximalCompact.lean#L114-L123

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_e5.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicInt
import Definitions.hex_21.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyMemMaximalCompact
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.IntegralAE
open GlobalTheory.InertSph (latAt)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {d : ℕ}

theorem GlobalTheory.IntegralAE.mulVec_eq_of_loc (W : Spc F E d) (v : Pl F) {A B : Matrix (Fin d) (Fin d) (AE F E)}
    (h : ∀ u : AF F, At (evFin F v) u → u • A = u • B) {z : Fin d → AE F E} (hz : z ∈ latAt W v) :
    A *ᵥ z = B *ᵥ z := by sorry
