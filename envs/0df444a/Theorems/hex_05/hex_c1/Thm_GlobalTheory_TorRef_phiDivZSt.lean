-- Prove2me | Theorems.hex_05.hex_c1.Thm_GlobalTheory_TorRef_phiDivZSt
-- name    : GlobalTheory.TorRef.phiDivZSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:33:17.301636+00:00
-- url     : https://prove2.me/theorems/05c1dbf6-cf4f-5821-9acd-b5427ef9dd92
-- title:
--   Tor Ref: phi Div ZSt
-- statement:
--   The Tor Ref construction uses the phi Div ZSt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PhiDivisorIntegralHolds.lean#L46-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PhiDivisorIntegralHolds.lean#L46-L63

import Mathlib
import Definitions.hex_7c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLinForms
import Definitions.hex_4c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeLinearFormNonnegStatement
import Definitions.hex_d5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionRankBoundStatement
import Definitions.hex_69.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRegularFunctionTraitOrderStatement
import Definitions.hex_26.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrderCompatibleStatement
import Definitions.hex_53.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorIntegralHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
open GlobalTheory GlobalTheory.TorRef

theorem GlobalTheory.TorRef.phiDivZSt : PhiDivZSt := by sorry
