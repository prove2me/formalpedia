-- Prove2me | Theorems.hex_0a.hex_4f.Thm_GlobalTheory_ThetaOrbit_pureA_smul
-- name    : GlobalTheory.ThetaOrbit.pureA_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:07:24.533492+00:00
-- url     : https://prove2.me/theorems/0a4fec85-4eda-5aa8-9fa4-1a7f41af02d9
-- title:
--   Theta Orbit: pure A smul
-- statement:
--   The Theta Orbit construction uses the pure A smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPairLineDerivativeTheta.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPairLineDerivativeTheta.lean#L13-L16

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a4.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelDecay
import Definitions.hex_fd.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzInfinitePlaceApproxStatement
import Definitions.hex_21.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineDerivativeSchwartzStatement
import Definitions.hex_ae.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairLineDerivativeTheta
import Theorems.hex_17.hex_5d.Thm_GlobalTheory_EvTame_pureA_smul
import Theorems.hex_5b.hex_e4.Thm_GlobalTheory_WeilAdm_pureA_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Filter Topology
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.ThetaOrbit

theorem GlobalTheory.ThetaOrbit.pureA_smul {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (c : ℂ) (f : SInf F κ) (g : (κ → Af F) → ℂ) :
    pureA F ⇑(c • f) g = c • pureA F ⇑f g := by sorry
