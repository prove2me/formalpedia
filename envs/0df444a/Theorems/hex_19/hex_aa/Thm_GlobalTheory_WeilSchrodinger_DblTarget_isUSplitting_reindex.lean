-- Prove2me | Theorems.hex_19.hex_aa.Thm_GlobalTheory_WeilSchrodinger_DblTarget_isUSplitting_reindex
-- name    : GlobalTheory.WeilSchrodinger.DblTarget.isUSplitting_reindex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T21:08:14.742816+00:00
-- url     : https://prove2.me/theorems/19aaccce-44cc-5dac-ac4b-18e0f35cd90d
-- title:
--   Dbl Target: is USplitting reindex
-- statement:
--   The Dbl Target construction uses the is USplitting reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousUgReindex.lean#L165-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousUgReindex.lean#L165-L172

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_cb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUgReindex
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (incM)
open GlobalTheory GlobalTheory.WeilSchrodinger GlobalTheory.WeilSchrodinger.DblTarget
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E] {c : E →ₐ[R] E} [Invertible (2 : R)]
variable [TopologicalSpace R] [TopologicalSpace E] {C : GlobalTheory.WeilM.TestClass R} {ψ : AddChar R ℂ} {ξ : E}
variable {ι ι' β : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype β] [DecidableEq β]
  {JA : Matrix ι ι E} {JB : Matrix β β E} {κ : Type} [Fintype κ]

theorem GlobalTheory.WeilSchrodinger.DblTarget.isUSplitting_reindex (e : ι ≃ ι') (d : GlobalTheory.WeilM.Darboux (GlobalTheory.WeilM.symp c ξ JA JB) κ) (J' : Matrix ι' ι' E)
    (hJ : Matrix.reindex e e JA = J') {f : GlobalTheory.WeilM.UG c J' →* Module.End ℂ ((κ → R) → ℂ)}
    (h : GlobalTheory.WeilM.IsUSplitting C ψ (transD c (reindexRows e d J' hJ)) (GlobalTheory.WeilM.actB c) f) :
    GlobalTheory.WeilM.IsUSplitting C ψ (transD c d) (GlobalTheory.WeilM.actB c) (f.comp (ugReindex e hJ)) := by sorry
