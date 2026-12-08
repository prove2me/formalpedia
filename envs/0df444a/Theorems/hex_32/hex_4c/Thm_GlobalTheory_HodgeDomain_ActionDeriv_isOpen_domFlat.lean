-- Prove2me | Theorems.hex_32.hex_4c.Thm_GlobalTheory_HodgeDomain_ActionDeriv_isOpen_domFlat
-- name    : GlobalTheory.HodgeDomain.ActionDeriv.isOpen_domFlat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T00:09:06.16007+00:00
-- url     : https://prove2.me/theorems/324cbddc-f26f-587d-b794-4a32a74787ec
-- title:
--   Action Deriv: is Open dom Flat
-- statement:
--   The Action Deriv construction uses the is Open dom Flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsOpenAndFderivMoebI.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsOpenAndFderivMoebI.lean#L12-L19

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_0f.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustStatementPfA
import Definitions.hex_f7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAndFderivMoebI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ENNReal
open GlobalTheory GlobalTheory.HodgeDomain GlobalTheory.HodgeDomain.ActionDeriv
variable {ι : Type} [Fintype ι] {p q : ℕ}

theorem GlobalTheory.HodgeDomain.ActionDeriv.isOpen_domFlat : IsOpen (DomFlat ι p q) := by sorry
