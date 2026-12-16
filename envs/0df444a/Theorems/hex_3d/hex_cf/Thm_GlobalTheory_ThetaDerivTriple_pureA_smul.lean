-- Prove2me | Theorems.hex_3d.hex_cf.Thm_GlobalTheory_ThetaDerivTriple_pureA_smul
-- name    : GlobalTheory.ThetaDerivTriple.pureA_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:20:10.941084+00:00
-- url     : https://prove2.me/theorems/3dcfbe2b-2cbd-5a4d-bcd3-3f6428bd116c
-- title:
--   Theta Deriv Triple: pure A smul
-- statement:
--   The Theta Deriv Triple construction uses the pure A smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaDerivativeLineW.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaDerivativeLineW.lean#L17-L20

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_00.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleRealWeilIdentity
import Definitions.hex_73.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzInfinitePlaceApprox
import Definitions.hex_70.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineDerivativeSchwartz
import Definitions.hex_23.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDerivativeLineW
import Theorems.hex_17.hex_5d.Thm_GlobalTheory_EvTame_pureA_smul
import Theorems.hex_0a.hex_4f.Thm_GlobalTheory_ThetaOrbit_pureA_smul
import Theorems.hex_5b.hex_e4.Thm_GlobalTheory_WeilAdm_pureA_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK
open Filter Topology Metric
noncomputable section
open scoped Classical Matrix
open GlobalTheory GlobalTheory.ThetaDerivTriple
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThetaDerivTriple.pureA_smul {κ : Type} [Fintype κ] (c : ℂ) (f : SInf F κ) (g : (κ → Af F) → ℂ) :
    pureA F ⇑(c • f) g = c • pureA F ⇑f g := by sorry
