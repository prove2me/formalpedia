-- Prove2me | Theorems.hex_18.hex_5f.Thm_GlobalTheory_Mum_OrigValExists_trF_unit
-- name    : GlobalTheory.Mum.OrigValExists.trF_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:19:13.062143+00:00
-- url     : https://prove2.me/theorems/185f6984-213a-54e6-8f40-41445d680082
-- title:
--   Orig Val Exists: tr F unit
-- statement:
--   The Orig Val Exists construction uses the tr F unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRigidifiedValueAtOrigin.lean#L52-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRigidifiedValueAtOrigin.lean#L52-L64

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_4b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkOfInjective
import Definitions.hex_21.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrigVal
import Definitions.hex_d0.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigidifiedValueAtOrigin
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
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.OrigValExists
variable {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) (α : D.X)

theorem GlobalTheory.Mum.OrigValExists.trF_unit (k : ℕ) (z : Sp R) (J I : (Sp R ⟶ D.P.A.left) → D.P.L.ι) :
    trF (L := D.P.L) (D.famφB α) (DegPre.famε k) (unitW D.P.A) z (fun i => J (unitW D.P.A ≫ D.famφB α i))
      (fun i => I (unitW D.P.A ≫ D.famφB α i)) =
    trF (L := D.P.L) (K := PUnit) (fun _ => eSec D.P.A) (fun _ => 1) (idW R) z (fun _ => J (idW R ≫ eSec D.P.A))
      (fun _ => I (idW R ≫ eSec D.P.A)) ^ k := by sorry
