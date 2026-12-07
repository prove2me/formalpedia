-- Prove2me | Theorems.hex_3b.hex_f8.Thm_GlobalTheory_CompanionTheory_LFUDom_coe_rowRep
-- name    : GlobalTheory.CompanionTheory.LFUDom.coe_rowRep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:55.679205+00:00
-- url     : https://prove2.me/theorems/3bf8d1e0-68a9-5222-8405-049d847ddcd7
-- title:
--   LFUDom: coe row Rep
-- statement:
--   The LFUDom construction uses the coe row Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FintypeResidue.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FintypeResidue.lean#L26-L29

import Mathlib
import Definitions.hex_ab.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_UBranch
import Definitions.hex_87.hex_42.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedCosets
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFUDom
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.LFUDom.coe_rowRep (i j : ℕ) (c : Fin j → 𝓀[F]) :
    (rowRep i j c : Matrix (Fin 2) (Fin 2) F) =
      !![(GLnLocal.uniformizer F : F) ^ i, digitSum F j c; 0, (GLnLocal.uniformizer F : F) ^ j] := by sorry
