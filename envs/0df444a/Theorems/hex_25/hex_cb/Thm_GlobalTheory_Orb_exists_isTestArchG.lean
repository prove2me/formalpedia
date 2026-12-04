-- Prove2me | Theorems.hex_25.hex_cb.Thm_GlobalTheory_Orb_exists_isTestArchG
-- name    : GlobalTheory.Orb.exists_isTestArchG
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:11:18.927412+00:00
-- url     : https://prove2.me/theorems/25cb7eb8-6d35-55ea-86a3-2553309cbe2c
-- title:
--   Orb: exists is Test Arch G
-- statement:
--   The Orb construction uses the exists is Test Arch G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableEmbeddingEquiv.lean#L307-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableEmbeddingEquiv.lean#L307-L321

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_44.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableEmbeddingEquiv
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AdelicU GlobalTheory.OpTrace NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open scoped ENNReal NNReal Topology ComplexConjugate ContDiff InnerProductSpace Matrix
noncomputable section
open GlobalTheory GlobalTheory.Orb
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S)

theorem GlobalTheory.Orb.exists_isTestArchG
    (h : ∀ ρ, haveI := (M.ds ρ).1
      ∃ (μ : Measure (Formalism.REAL.UJ (M.ε ρ))) (_ : μ.IsHaarMeasure) (f : Formalism.REAL.UJ (M.ε ρ) → ℂ),
        IsPseudoCoeff (ujMat (M.ε ρ)) μ (ujRep (M.ds ρ).2.2.1) f)
    (μa : ∀ w, Measure (GArch D.sp.cm.sig V.gram w)) [∀ w, (μa w).IsHaarMeasure] : ∃ fa, IsTestArchG M μa fa := by sorry
