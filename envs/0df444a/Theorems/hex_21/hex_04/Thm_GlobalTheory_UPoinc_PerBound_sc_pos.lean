-- Prove2me | Theorems.hex_21.hex_04.Thm_GlobalTheory_UPoinc_PerBound_sc_pos
-- name    : GlobalTheory.UPoinc.PerBound.sc_pos
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T03:15:10.658303+00:00
-- url     : https://prove2.me/theorems/2104d3b2-68af-5aaa-a6ca-a865ad5bd254
-- title:
--   Per Bound: sc pos
-- statement:
--   The Per Bound construction uses the sc pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassicalTraitPeriodsBoundedBelowClosedPoint.lean#L24-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassicalTraitPeriodsBoundedBelowClosedPoint.lean#L24-L40

import Mathlib
import Definitions.hex_6b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSetupRegularOverModuliPointStatement
import Definitions.hex_a6.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteRegularThetaSetupCoverStatement
import Definitions.hex_c5.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPadicTraitLiftFiniteThroughPointStatement
import Definitions.hex_21.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedSingletonOfIsFiniteOfIsClosedImageStatement
import Definitions.hex_b8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryClassicalTraitPeriodsBoundedBelowStatement
import Definitions.hex_a5.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowNormValLeUnitaryThetaFiniteModelsStatement
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterGroupFinrankLeMinSignatureUnitaryTrait
import Definitions.hex_73.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassicalTraitPeriodsBoundedBelowClosedPoint
import Theorems.hex_47.hex_59.Thm_Formalism_MainNotions_Lnk_sc_pos
import Theorems.hex_c2.hex_bd.Thm_GlobalTheory_UPoinc_ShortBound_sc_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.PerBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {C : UCompact Xo c} {X₁ : USetup C} {p : ℕ} [Fact p.Prime] {z₁ : X₁.M.Z}

theorem GlobalTheory.UPoinc.PerBound.sc_pos (t : UCTrait X₁ p z₁) : 0 < t.sc := by sorry
