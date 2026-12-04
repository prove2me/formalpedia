-- Prove2me | Theorems.hex_34.hex_f7.Thm_GlobalTheory_FunObj_CosetTT_homL_smul
-- name    : GlobalTheory.FunObj.CosetTT.homL_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:45:11.571897+00:00
-- url     : https://prove2.me/theorems/34f7b3bb-ac76-58fd-9484-6ba1a5db1447
-- title:
--   Coset TT: hom L smul
-- statement:
--   The Coset TT construction uses the hom L smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitBlockCosetThetaVectorMemThetaFunctions.lean#L60-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitBlockCosetThetaVectorMemThetaFunctions.lean#L60-L70

import Mathlib
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_0e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaFunctionsAllLevelsClosure
import Definitions.hex_78.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActAApply
import Definitions.hex_cf.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitBlockCosetThetaVectorMemThetaFunctions
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
open scoped nonZeroDivisors
open GlobalTheory.InertSign
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.CosetTT
variable {D : D7}

theorem GlobalTheory.FunObj.CosetTT.homL_smul {𝔪 : Ideal (𝓞 D.host.E)} {a d M : ℕ}
    (hM : ∀ v ∈ skewLat D 𝔪 d, (M : 𝓞 D.host.E) • v ∈ stdL D d) :
    homL D (stdL D a) (skewLat D 𝔪 d) ≤ (homL D (stdL D a) (stdL D d)).comap
      (LinearMap.lsmul (𝓞 D.host.E) (Matrix (Fin d) (Fin a) D.host.E) (M : 𝓞 D.host.E)) := by sorry
