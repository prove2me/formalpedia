-- Prove2me | Theorems.hex_0f.hex_ed.Thm_GlobalTheory_Proof_frame_combination_coeff_unique_pairwise_letters
-- name    : GlobalTheory.Proof.frame_combination_coeff_unique.pairwise_letters
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:23:52.101657+00:00
-- url     : https://prove2.me/theorems/0fed5f48-345b-5ac3-9f8d-9000bbacfaac
-- title:
--   frame combination coeff unique: pairwise letters
-- statement:
--   The frame combination coeff unique construction uses the pairwise letters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FrameCombinationCoeffUnique.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FrameCombinationCoeffUnique.lean#L20-L30

import Mathlib
import Definitions.hex_96.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBlockMetricDiagForm
import Definitions.hex_3a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LetterConjugation
import Definitions.hex_40.hex_b3.Def_Development_AbelianVarietyTheory_Statements_HeightBoundStatement_HTBoundSt
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
import Definitions.hex_14.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameCombinationCoeffUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier
open Formalism.MainNotions.DIV.Cons (intO)
open ReciprocityTheory.ChartRestriction.G.PullbackSections MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.frame_combination_coeff_unique
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}

theorem GlobalTheory.Proof.frame_combination_coeff_unique.pairwise_letters (Dw : Datum H) :
    (letters Dw).Pairwise fun x y : GlobalTheory.ShFam.Pad.Letter Dw => x.1 = y.1 → (x.2 : ℕ) < y.2 := by sorry
