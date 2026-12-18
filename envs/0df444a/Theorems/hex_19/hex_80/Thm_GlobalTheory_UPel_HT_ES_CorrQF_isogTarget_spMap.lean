-- Prove2me | Theorems.hex_19.hex_80.Thm_GlobalTheory_UPel_HT_ES_CorrQF_isogTarget_spMap
-- name    : GlobalTheory.UPel.HT.ES.CorrQF.isogTarget_spMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T07:30:48.762475+00:00
-- url     : https://prove2.me/theorems/1980d4d3-4cc0-5fe7-9fa2-9fb43eea6413
-- title:
--   Corr QF: isog Target sp Map
-- statement:
--   The Corr QF construction uses the isog Target sp Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPIsogenyTargetOfPointPairFieldExtension.lean#L59-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPIsogenyTargetOfPointPairFieldExtension.lean#L59-L73

import Mathlib
import Definitions.hex_2d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogTarget
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectPullbackBis
import Definitions.hex_90.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyOfFinitePresentationOfIsQProjOver
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHeckeOfIsHeckeWit
import Definitions.hex_4f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPotentialBlockDecomposition
import Definitions.hex_a0.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPIsogenyTargetOfPointPairFieldExtension
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ES GlobalTheory.UPel.HT.ES.CorrQF
open GlobalTheory.DrinLev.HT.HeckePt GlobalTheory.CechPic
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ}

theorem GlobalTheory.UPel.HT.ES.CorrQF.isogTarget_spMap : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (N : ℕ)
    (M : Model b N) (c : ℕ) (k L : Type) [Field k] [Field L] (j : k →+* L) (ξ ζ : Sp k ⟶ M.X),
    CorrQF.IsogTarget M c ξ ζ → CorrQF.IsogTarget M c (spMap j ≫ ξ) (spMap j ≫ ζ) := by sorry
