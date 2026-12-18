-- Prove2me | Theorems.hex_11.hex_3d.Thm_GlobalTheory_HTVert_sub_mem_span_range
-- name    : GlobalTheory.HTVert.sub_mem_span_range
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T06:56:18.146488+00:00
-- url     : https://prove2.me/theorems/113d1773-e7e5-540c-9fc4-7fa4053ed8d9
-- title:
--   HTVert: sub mem span range
-- statement:
--   The HTVert construction uses the sub mem span range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamHodgeTateDifferenceKilled.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamHodgeTateDifferenceKilled.lean#L13-L22

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_00.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticMixedVolumeParameterMaxTwoStatement
import Definitions.hex_14.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticMixedVolumeKillsDifferenceStatement
import Definitions.hex_83.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamHodgeTateDifferenceKilled
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.HTVert
open MvPolynomial Formalism.BasicNotions.DV

theorem GlobalTheory.HTVert.sub_mem_span_range {σ A : Type} [CommRing A] [Algebra ℝ A] (f g : MvPolynomial σ ℝ →ₐ[ℝ] A)
    (Q : MvPolynomial σ ℝ) : f Q - g Q ∈ Ideal.span (Set.range fun i => f (X i) - g (X i)) := by sorry
