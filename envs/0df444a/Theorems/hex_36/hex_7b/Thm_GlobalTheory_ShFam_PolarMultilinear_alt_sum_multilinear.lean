-- Prove2me | Theorems.hex_36.hex_7b.Thm_GlobalTheory_ShFam_PolarMultilinear_alt_sum_multilinear
-- name    : GlobalTheory.ShFam.PolarMultilinear.alt_sum_multilinear
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:13:39.351417+00:00
-- url     : https://prove2.me/theorems/367bb28e-06f7-5369-a0e1-1ba74e8649ad
-- title:
--   Polar Multilinear: alt sum multilinear
-- statement:
--   The Polar Multilinear construction uses the alt sum multilinear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AltSumMultilinear.lean#L48-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AltSumMultilinear.lean#L48-L80

import Mathlib
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmpleOnAbelianBase
import Definitions.hex_86.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AltSumMultilinear
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.PolarMultilinear

theorem GlobalTheory.ShFam.PolarMultilinear.alt_sum_multilinear {A : Type} [AddCommGroup A] {d : ℕ}
    (M : MultilinearMap ℤ (fun _ : Fin d => A) ℝ)
    (hM : ∀ (σ : Equiv.Perm (Fin d)) (a : Fin d → A), M (a ∘ σ) = M a) (a : Fin d → A) :
    (∑ T : Finset (Fin d), (-1 : ℝ) ^ (d - T.card) * M fun _ => ∑ i ∈ T, a i) =
      (d.factorial : ℝ) * M a := by sorry
