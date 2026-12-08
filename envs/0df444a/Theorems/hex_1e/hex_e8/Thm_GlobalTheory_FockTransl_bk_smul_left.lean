-- Prove2me | Theorems.hex_1e.hex_e8.Thm_GlobalTheory_FockTransl_bk_smul_left
-- name    : GlobalTheory.FockTransl.bk_smul_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T01:35:05.745902+00:00
-- url     : https://prove2.me/theorems/1ee89649-d609-5107-9fa3-54f8a882d961
-- title:
--   Fock Transl: bk smul left
-- statement:
--   The Fock Transl construction uses the bk smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralBargmannEqZeroOfMoments.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralBargmannEqZeroOfMoments.lean#L18-L22

import Mathlib
import Definitions.hex_23.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjMono
import Definitions.hex_ad.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableConjMonomialBargmannGaussianStatement
import Definitions.hex_94.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralBargmannEqZeroOfMoments
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockTransl
open Formalism.L2.Ker (VCx DVar derivAt0)
noncomputable section
open GlobalTheory GlobalTheory.FockTransl
variable {ι : Type} [Fintype ι] {a b : ℕ}

theorem GlobalTheory.FockTransl.bk_smul_left (c : ι → ℝ) (u : ℂ) (z₀ z : VCx ι a b) : bk c (u • z₀) z = u * bk c z₀ z := by sorry
