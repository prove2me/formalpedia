-- Prove2me | Theorems.hex_0a.hex_7c.Thm_GlobalTheory_Growth_mem_bkCond_of
-- name    : GlobalTheory.Growth.mem_bkCond_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:42:21.501548+00:00
-- url     : https://prove2.me/theorems/0a7c58d8-d9d4-553f-889e-8bedddf5cc7f
-- title:
--   Growth: mem bk Cond of
-- statement:
--   The Growth construction uses the mem bk Cond of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ChebotarevInductionGrowBoundOfPresentation.lean#L40-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ChebotarevInductionGrowBoundOfPresentation.lean#L40-L57

import Mathlib
import Definitions.hex_f2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepresentsOfComputes
import Definitions.hex_71.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetMemSpanAdjugate
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOneOfMemProKer
import Definitions.hex_fc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CokEquivOfExact
import Definitions.hex_8f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffMemOfPowMul
import Definitions.hex_99.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffMemOfToLamMem
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevInductionGrowBoundOfPresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
  GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet
open GlobalTheory GlobalTheory.Growth

theorem GlobalTheory.Growth.mem_bkCond_of {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] {R : Type} [CommRing R]
    {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M]
    {rho : Representation R (G F Ω) M} {A : Formalism.GaloisCohomology.Places F Ω} {l : ℕ} {S S' : Set (HeightOneSpectrum (𝓞 F))}
    {L : ∀ v, Submodule R (H1 (rho.comp (Dec (F := F) (A.1 v)).subtype))} {v : HeightOneSpectrum (𝓞 F)}
    {y : H1 (rho.comp (Dec (F := F) (A.1 v)).subtype)} (hy : y ∈ Formalism.GaloisCohomology.bkCond rho A l S L v)
    (h : ((l : ℕ) : 𝓞 F) ∉ v.asIdeal → v ∉ S' → v ∉ S ∨ y ∈ Formalism.GaloisCohomology.unrAt rho (A.1 v)) :
    y ∈ Formalism.GaloisCohomology.bkCond rho A l S' L v := by sorry
