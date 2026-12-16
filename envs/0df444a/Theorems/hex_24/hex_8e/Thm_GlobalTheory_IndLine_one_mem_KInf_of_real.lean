-- Prove2me | Theorems.hex_24.hex_8e.Thm_GlobalTheory_IndLine_one_mem_KInf_of_real
-- name    : GlobalTheory.IndLine.one_mem_KInf_of_real
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:26:28.496477+00:00
-- url     : https://prove2.me/theorems/248eebdb-e33c-547b-a1b9-f474fc21f2d6
-- title:
--   Ind Line: one mem KInf of real
-- statement:
--   The Ind Line construction uses the one mem KInf of real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBRealPlaceH1Branch.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBRealPlaceH1Branch.lean#L23-L29

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_08.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaLiftCompatibleStatement
import Definitions.hex_64.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaLiftVanishingStatement
import Definitions.hex_9b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaLiftRecursionStatement
import Definitions.hex_be.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteCompactLeviLiftStatement
import Definitions.hex_a7.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBRealPlaceH1Branch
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
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IndLine

theorem GlobalTheory.IndLine.one_mem_KInf_of_real {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {m : ℕ} (X : Spc F E m) (τ : ∀ w : InfinitePlace F, EmbOver E w) : (1 : UA σ X.J) ∈ KInf σ X τ := by sorry
