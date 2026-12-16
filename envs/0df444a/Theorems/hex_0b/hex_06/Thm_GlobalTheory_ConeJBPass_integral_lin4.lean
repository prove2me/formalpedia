-- Prove2me | Theorems.hex_0b.hex_06.Thm_GlobalTheory_ConeJBPass_integral_lin4
-- name    : GlobalTheory.ConeJBPass.integral_lin4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:32:17.660061+00:00
-- url     : https://prove2.me/theorems/0b065862-1ab0-5ad2-8ec8-d5fd4aa87456
-- title:
--   Cone JBPass: integral lin4
-- statement:
--   The Cone JBPass construction uses the integral lin4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerIdelesHaarThird.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerIdelesHaarThird.lean#L23-L32

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_42.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfolding
import Definitions.hex_c5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerCompact
import Definitions.hex_85.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationBHaarMeasureIntegralStatement
import Definitions.hex_c2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationBHaarMeasureUnfoldingStatement
import Definitions.hex_bc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIdelesHaarThird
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
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallMidJB
noncomputable section
open GlobalTheory GlobalTheory.ConeJBPass

theorem GlobalTheory.ConeJBPass.integral_lin4 {α V : Type} [MeasurableSpace α] {ρ : Measure α} (L : V → α → ℂ) (hL : ∀ v, Integrable (L v) ρ)
    (x₁ x₂ x₃ x₄ : V) (A A' : ℂ) :
    (∫ q, L x₁ q ∂ρ) - A' * (∫ q, L x₂ q ∂ρ) - A * (∫ q, L x₃ q ∂ρ) + A * A' * (∫ q, L x₄ q ∂ρ) =
      ∫ q, (L x₁ q - A' * L x₂ q - A * L x₃ q + A * A' * L x₄ q) ∂ρ := by sorry
