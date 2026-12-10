-- Prove2me | Theorems.hex_2c.hex_d8.Thm_GlobalTheory_LocM_Inhab_isDiag_self
-- name    : GlobalTheory.LocM.Inhab.isDiag_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T07:08:18.900867+00:00
-- url     : https://prove2.me/theorems/2cd8ec90-df8f-557a-8074-6e725a01db65
-- title:
--   Inhab: is Diag self
-- statement:
--   The Inhab construction uses the is Diag self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsOpenImmersionGeneric.lean#L416-L421
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsOpenImmersionGeneric.lean#L416-L421

import Mathlib
import Definitions.hex_9a.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsNatDiagIffIsDiag
import Definitions.hex_ae.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsOpenChartFramedPointTestRing
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_03.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsTransitionUnique
import Definitions.hex_3f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsDiscreteValuationRingPlace
import Definitions.hex_6b.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsOpenImmersionGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Inhab
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
variable {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ}
open GlobalTheory.Frames.EigenBaseChange
variable {Y : LocalSystem Xo p W} {i₀ : Idx H p}

theorem GlobalTheory.LocM.Inhab.isDiag_self (hp : p ≠ 0) (hW : (p : ℂ) ∈ W.nonunits) (Z : Mdl Y i₀) : IsDiag Z Z Z := by sorry
