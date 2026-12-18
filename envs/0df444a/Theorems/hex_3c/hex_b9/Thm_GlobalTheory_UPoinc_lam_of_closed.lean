-- Prove2me | Theorems.hex_3c.hex_b9.Thm_GlobalTheory_UPoinc_lam_of_closed
-- name    : GlobalTheory.UPoinc.lam_of_closed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T03:14:37.42012+00:00
-- url     : https://prove2.me/theorems/3cb94e6f-8118-5873-bacb-dc2b547efca2
-- title:
--   UPoinc: lam of closed
-- statement:
--   The UPoinc construction uses the lam of closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassicalTraitPeriodsBoundedBelowClosedPoint.lean#L62-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassicalTraitPeriodsBoundedBelowClosedPoint.lean#L62-L103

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
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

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
open GlobalTheory.UPoinc.PerBound

theorem GlobalTheory.UPoinc.lam_of_closed : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (C : UCompact Xo c) (X₁ : USetup C) (p : ℕ) [Fact p.Prime] (z₁ : X₁.M.Z), IsClosed ({z₁} : Set X₁.M.Z) → ∃ K : ℝ, ∀ (t : UCTrait X₁ p z₁) (x : t.T.P.D.toPre.X), x ≠ 0 → ∃ h ∈ maximalIdeal (X₁.M.Z.presheaf.stalk z₁), Real.exp (-(K * (t.sc * t.T.be x x))) ≤ ‖t.val h‖ := by sorry
