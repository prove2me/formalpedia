-- Prove2me | Theorems.hex_02.hex_e0.Thm_GlobalTheory_Mum_UpExt_isExtension_secPull
-- name    : GlobalTheory.Mum.UpExt.isExtension_secPull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:46:58.781897+00:00
-- url     : https://prove2.me/theorems/02e0670d-0a81-5b7a-998a-eb74aea3a161
-- title:
--   Up Ext: is Extension sec Pull
-- statement:
--   The Up Ext construction uses the is Extension sec Pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsExtensionSecPull.lean#L73-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsExtensionSecPull.lean#L73-L74

import Mathlib
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_50.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFinsetRepresentatives
import Definitions.hex_7a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_VGeIffExtended
import Definitions.hex_03.hex_93.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SymFrameClause
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_d6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExtensionSecPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.UpExt
open GlobalTheory.FieldBaseChange
variable {R : Type} [CommRing R] [IsDomain R]
variable (A : PolAV (Sp (FractionRing R)))
variable (E F : Type) [Field E] [Field F] [Algebra (FractionRing R) E] [Algebra (FractionRing R) F] [Algebra E F]
    [IsScalarTower (FractionRing R) E F]

theorem GlobalTheory.Mum.UpExt.isExtension_secPull (N : ℕ) : IsExtension (secPull A E F N) := by sorry
