-- Prove2me | Theorems.hex_07.hex_15.Thm_GlobalTheory_ThK_InfBUnip_rho_add_of_form
-- name    : GlobalTheory.ThK.InfBUnip.rho_add_of_form
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T12:08:28.525228+00:00
-- url     : https://prove2.me/theorems/0715f491-f9b0-59fe-aadb-2f5ad163d664
-- title:
--   Inf BUnip: rho add of form
-- statement:
--   The Inf BUnip construction uses the rho add of form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTripleLocalPartCaseBSecond.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTripleLocalPartCaseBSecond.lean#L18-L28

import Mathlib
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
import Definitions.hex_c8.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalEigenTripleStatement
import Definitions.hex_f4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFixingVectorPreserves
import Definitions.hex_df.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TmulSumEqZeroOfPureTensorFunctionZero
import Definitions.hex_37.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionUnitaryCompact
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTripleLocalPartCaseBSecond
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.InfBUnip

theorem GlobalTheory.ThK.InfBUnip.rho_add_of_form {R : Type} [CommRing R] [Invertible (2 : R)] {V : Type} [AddCommGroup V] [Module R V]
    {Bf : V → V → R} {κ : Type} [Fintype κ] (d : Darboux Bf κ) (ψ : AddChar R ℂ) {u v : V} (h0 : Bf u v = 0)
    (φ : (κ → R) → ℂ) : d.rho ψ (u + v) φ = d.rho ψ u (d.rho ψ v φ) := by sorry
