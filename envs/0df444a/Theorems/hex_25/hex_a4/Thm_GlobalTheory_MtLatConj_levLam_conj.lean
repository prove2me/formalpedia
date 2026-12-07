-- Prove2me | Theorems.hex_25.hex_a4.Thm_GlobalTheory_MtLatConj_levLam_conj
-- name    : GlobalTheory.MtLatConj.levLam_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:09:20.690105+00:00
-- url     : https://prove2.me/theorems/25a4318a-8bcb-5878-a60f-d5e151e82f93
-- title:
--   Mt Lat Conj: lev Lam conj
-- statement:
--   The Mt Lat Conj construction uses the lev Lam conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LevelCharacterApplyEqLevelFunctionSwap.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LevelCharacterApplyEqLevelFunctionSwap.lean#L64-L68

import Definitions.hex_10.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapVVSymmMapVV
import Definitions.hex_ef.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientMapUniqueBijectiveComplexExtensionStatement
import Definitions.hex_0c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActOfMemGfC
import Definitions.hex_3d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelCharacterApplyEqLevelFunctionSwap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ExportSeries GlobalTheory.ConjTwist GlobalTheory.SeriesTie.Scale
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.MtLatConj
variable {D : D7}

theorem GlobalTheory.MtLatConj.levLam_conj {S T : HSp D} {B : Base S T} (hB : B.Good) {τ : ℂ ≃+* ℂ} {ψ ψ' : Twist D Circle} (hψ : ψ.Good)
    (hψ' : ψ'.Good) (hcc : ConjChar τ ψ ψ') (hf : FixDat B τ) (k : B.levJ ψ') :
    ((B.levLam ψ' k : ℂˣ) : ℂ) = τ ((B.levLam ψ ⟨k.1, mem_levJ_of B hcc.1 k.2⟩ : ℂˣ) : ℂ) := by sorry
