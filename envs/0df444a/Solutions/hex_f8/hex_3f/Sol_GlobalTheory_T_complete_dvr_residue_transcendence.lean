-- Prove2me | solution 1 for GlobalTheory.T.complete_dvr_residue_transcendence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:00:58.573938+00:00
-- url     : https://prove2.me/submissions/96237c40-42bd-454b-a396-f0f44a0e62c5

import Mathlib
import Definitions.hex_47.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteDvrResidueTranscendence
import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_64.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteDvrResidueTranscendenceStatement
import Theorems.hex_cb.hex_b2.Thm_GlobalTheory_GaussCountable_exists_gaussExtension


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FactorDepth
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ T : CDVR, ∃ (T' : CDVR) (φ : T.V →+* T'.V) (_ : IsLocalHom φ), Function.Injective φ ∧ ∃ t : ℕ → ResidueField T'.V, (letI := (ResidueField.map φ).toAlgebra; AlgebraicIndependent (ResidueField T.V) t) := by
  first | exact @GlobalTheory.GaussCountable.exists_gaussExtension | exact GlobalTheory.GaussCountable.exists_gaussExtension | (intros; apply GlobalTheory.GaussCountable.exists_gaussExtension <;> assumption)
end _root_.GlobalTheory.T
