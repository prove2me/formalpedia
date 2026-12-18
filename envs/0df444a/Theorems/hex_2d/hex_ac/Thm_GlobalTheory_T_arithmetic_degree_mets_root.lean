-- Prove2me | Theorems.hex_2d.hex_ac.Thm_GlobalTheory_T_arithmetic_degree_mets_root
-- name    : GlobalTheory.T.arithmetic_degree_mets_root
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:40:57.271921+00:00
-- url     : https://prove2.me/theorems/2dacbafc-236b-5cc0-b065-9f0e7e1da3e0
-- title:
--   T: arithmetic degree mets root
-- statement:
--   The T construction uses the arithmetic degree mets root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreeMetsRootStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreeMetsRootStatement.lean#L9-L10

import Mathlib
import Definitions.hex_6f.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeMetsRoot
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeMetsRootStatement
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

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
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagPoly GlobalTheory.FlagAr Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.arithmetic_degree_mets_root : Hypotheses2 → HypothesesH → ∀ (D : D7) (O : Setup D), O.Core → ∀ τ τ' : D.what₂.Tau, ∃ σ : Equiv.Perm D.what₂.Tau, σ τ = τ' ∧ ∀ x : GlobalTheory.ShFam.ToroidalCompactificationData O.s, ∃ x' : GlobalTheory.ShFam.ToroidalCompactificationData O.s, ∀ (B R : ℝ) (u : D.what₂.Tau → Fin O.N → ℝ), (GlobalTheory.ShFam.Pad.arIn O.s O.Φ (GlobalTheory.ShFam.metsOf x O.Φ)).arDeg (GlobalTheory.FlagAr.setB O.Y B) R (linRoot (fun ρ i => u (σ ρ) i) ^ (Formalism.DegreeFormula.dimFl D.what₂.Tau O.N + 1)) = (GlobalTheory.ShFam.Pad.arIn O.s O.Φ (GlobalTheory.ShFam.metsOf x' O.Φ)).arDeg (GlobalTheory.FlagAr.setB O.Y B) R (linRoot u ^ (Formalism.DegreeFormula.dimFl D.what₂.Tau O.N + 1)) := by sorry
