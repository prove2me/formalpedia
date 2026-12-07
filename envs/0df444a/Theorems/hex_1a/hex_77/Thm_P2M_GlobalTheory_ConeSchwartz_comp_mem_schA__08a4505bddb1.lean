-- Prove2me | Theorems.hex_1a.hex_77.Thm_P2M_GlobalTheory_ConeSchwartz_comp_mem_schA__08a4505bddb1
-- name    : P2M_GlobalTheory_ConeSchwartz_comp_mem_schA__08a4505bddb1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:35:32.587154+00:00
-- url     : https://prove2.me/theorems/1a772b53-72ce-5e6d-8f0e-99d3c089ec2a
-- title:
--   P2 M Global Theory Cone Schwartz comp mem sch A  08a4505bddb1: P2 M Global Theory Cone Schwartz comp mem sch A  08a4505bddb1
-- statement:
--   The P2 M Global Theory Cone Schwartz comp mem sch A  08a4505bddb1 construction uses the P2 M Global Theory Cone Schwartz comp mem sch A  08a4505bddb1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigurationStabiliserMeasure.lean#L20-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigurationStabiliserMeasure.lean#L20-L34

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c0.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAdelicSchwartzSpaceOfLevelCompactSchwartz
import Definitions.hex_bb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenStabilizerTriplesStatement
import Definitions.hex_31.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenStabilizerIntegralStatement
import Definitions.hex_bf.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarEigenUnfoldingStatement
import Definitions.hex_30.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationStabiliserMeasure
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
noncomputable section
open GlobalTheory GlobalTheory.ConeSchwartz
open scoped Classical

theorem P2M_GlobalTheory_ConeSchwartz_comp_mem_schA__08a4505bddb1 {F : Type} [Field F] [NumberField F] {κ κ' : Type} [Fintype κ] [Fintype κ'] (σ : κ ≃ κ')
    {Φ : (κ → AF F) → ℂ} (hΦ : Φ ∈ schA F κ) : (fun x : κ' → AF F => Φ (x ∘ σ)) ∈ schA F κ' := by sorry

alias «GlobalTheory».«ConeSchwartz».«comp_mem_schA'» := P2M_GlobalTheory_ConeSchwartz_comp_mem_schA__08a4505bddb1
