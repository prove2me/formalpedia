-- Prove2me | Theorems.hex_31.hex_d3.Thm_GlobalTheory_PolDeg_exists_half_rank_one
-- name    : GlobalTheory.PolDeg.exists_half_rank_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:11:17.108684+00:00
-- url     : https://prove2.me/theorems/31d39729-152f-53f9-a156-2a76e32964c1
-- title:
--   Pol Deg: exists half rank one
-- statement:
--   The Pol Deg construction uses the exists half rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHalfRankOne.lean#L113-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHalfRankOne.lean#L113-L116

import Mathlib
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_a6.hex_ee.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__EqZeroIffSubsingleton_b2bcc44c826ba9bb
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_32.hex_09.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_XValuePf
import Definitions.hex_8d.hex_56.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_QuotientTiedToDatum
import Definitions.hex_a7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InhabitedAndRefines
import Definitions.hex_0c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfRankOne
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolDeg
variable {R : Type} [CommRing R] [IsDomain R]

theorem GlobalTheory.PolDeg.exists_half_rank_one (k : Type) [Field k] : ∃ (Q : Data (PowerSeries k)) (D : DegPre (PowerSeries k)) (e : D.X ≃+ Q.X),
    Module.finrank ℤ Q.X = 1 ∧ Half Q (RingHom.id _) D e (fun _ _ => 1) ∧ EvenDefect D fun _ => 1 := by sorry
