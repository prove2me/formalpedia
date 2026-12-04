-- Prove2me | Theorems.hex_29.hex_9d.Thm_GlobalTheory_Ex_OneGen_exists_sec_pull_locus
-- name    : GlobalTheory.Ex.OneGen.exists_sec_pull_locus
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:44:34.756047+00:00
-- url     : https://prove2.me/theorems/299de284-2796-544e-be2b-2a19c115bd32
-- title:
--   One Gen: exists sec pull locus
-- statement:
--   The One Gen construction uses the exists sec pull locus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsNzOfPolAt.lean#L18-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsNzOfPolAt.lean#L18-L51

import Mathlib
import Definitions.hex_dc.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRigidificationPullbackCompatibleIso
import Definitions.hex_d4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecUnitClosedFibre
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_45.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNzOfPolAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.ThetaPtMove GlobalTheory.ConstFam
open GlobalTheory.Ex.OneGen GlobalTheory.UT
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.OneGen
open ReciprocityTheory.ChartRestriction.G.H1.SectionArithmetic

theorem GlobalTheory.Ex.OneGen.exists_sec_pull_locus {X Y : Scheme.{0}} {L : LB X} (s : LB.Sec L) (φ : Y ⟶ X) :
    ∃ s' : LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => φ) (fun _ => 1)),
      nonzeroLocus s' = φ ⁻¹ᵁ nonzeroLocus s := by sorry
