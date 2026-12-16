-- Prove2me | Theorems.hex_31.hex_84.Thm_GlobalTheory_ShFam_Pad_vDiff_spec
-- name    : GlobalTheory.ShFam.Pad.vDiff_spec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:11:39.221141+00:00
-- url     : https://prove2.me/theorems/318490a1-5f42-5805-acd3-536777f08c55
-- title:
--   Pad: v Diff spec
-- statement:
--   The Pad construction uses the v Diff spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MultiplicityDifferentEq.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MultiplicityDifferentEq.lean#L34-L40

import Mathlib
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmpleOnAbelianBase
import Definitions.hex_7c.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_PadicValNatAbsNormEqZero
import Definitions.hex_d5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicityDifferentEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad

theorem GlobalTheory.ShFam.Pad.vDiff_spec (D : D7) (p : ℕ) : 0 ≤ vDiff D.host.E p ∧ (DV.UnramE D p → vDiff D.host.E p = 0) ∧
    (p.Prime → ∀ w : HeightOneSpectrum (𝓞 D.host.E), (p : 𝓞 D.host.E) ∈ w.asIdeal →
      (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.host.E)) : ℝ) = (eWL D.host.E w : ℝ) * vDiff D.host.E p) := by sorry
