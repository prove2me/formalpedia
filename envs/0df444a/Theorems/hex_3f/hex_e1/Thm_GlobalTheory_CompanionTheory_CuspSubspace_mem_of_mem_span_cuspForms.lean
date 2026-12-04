-- Prove2me | Theorems.hex_3f.hex_e1.Thm_GlobalTheory_CompanionTheory_CuspSubspace_mem_of_mem_span_cuspForms
-- name    : GlobalTheory.CompanionTheory.CuspSubspace.mem_of_mem_span_cuspForms
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:01:17.785747+00:00
-- url     : https://prove2.me/theorems/3fe1ee94-f89e-5091-8b40-2e1dd7a37187
-- title:
--   Cusp Subspace: mem of mem span cusp Forms
-- statement:
--   The Cusp Subspace construction uses the mem of mem span cusp Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalGeneralizedSpaceSpanClosed.lean#L12-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalGeneralizedSpaceSpanClosed.lean#L12-L39

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_CuspInvariantsFinite_CuspInvFin
import Definitions.hex_51.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericFiniteByInduction
import Definitions.hex_49.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnFundamentalDomain
import Definitions.hex_b7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalGeneralizedSpaceSpanClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspSubspace

theorem GlobalTheory.CompanionTheory.CuspSubspace.mem_of_mem_span_cuspForms :
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (L : Subgroup (GL (Fin a) (Af E)))
      (W : Type) [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (Kinf E a) W)
      (J : Set (Module.End ℂ (Sm E a))),
      ∀ φ ∈ Submodule.span ℂ {φ : Sm E a | φ ∈ genSpace L ρ J ∧ IsCuspidal φ.1},
        φ ∈ genSpace L ρ J ∧ IsCuspidal φ.1 := by sorry
