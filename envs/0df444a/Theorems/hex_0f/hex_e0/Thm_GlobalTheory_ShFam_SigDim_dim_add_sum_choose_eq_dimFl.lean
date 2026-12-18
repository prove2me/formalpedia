-- Prove2me | Theorems.hex_0f.hex_e0.Thm_GlobalTheory_ShFam_SigDim_dim_add_sum_choose_eq_dimFl
-- name    : GlobalTheory.ShFam.SigDim.dim_add_sum_choose_eq_dimFl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:28:51.14551+00:00
-- url     : https://prove2.me/theorems/0fe016bc-69e9-5338-a45c-f18e7308fb8d
-- title:
--   Sig Dim: dim add sum choose eq dim Fl
-- statement:
--   The Sig Dim construction uses the dim add sum choose eq dim Fl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagDimEqShimuraDim.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagDimEqShimuraDim.lean#L10-L13

import Mathlib
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_86.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceDimensionEqSumChoose
import Definitions.hex_ff.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulCardPsi
import Definitions.hex_f5.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagDimEqShimuraDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.SigDim

theorem GlobalTheory.ShFam.SigDim.dim_add_sum_choose_eq_dimFl : ∀ {D : D7} {A : Amb D} {N j : ℕ} (S : Sig A N j),
    S.Dw.dim + ∑ τ, (S.Dw.mult τ).choose 2 = Formalism.DegreeFormula.dimFl D.what₂.Tau N := by sorry
