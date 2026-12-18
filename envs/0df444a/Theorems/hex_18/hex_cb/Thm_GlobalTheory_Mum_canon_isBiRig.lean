-- Prove2me | Theorems.hex_18.hex_cb.Thm_GlobalTheory_Mum_canon_isBiRig
-- name    : GlobalTheory.Mum.canon_isBiRig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:43:14.98593+00:00
-- url     : https://prove2.me/theorems/18cbdb10-38e0-5ee6-9654-37560ac7c74a
-- title:
--   Mum: canon is Bi Rig
-- statement:
--   The Mum construction uses the canon is Bi Rig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalFamilyBundleBirigidSymmetric.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalFamilyBundleBirigidSymmetric.lean#L15-L23

import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_03.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundlePullbackHomPairTrivialAxesStatement
import Definitions.hex_a3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundlePullbackInclusionFactorSymmetricStatement
import Definitions.hex_0a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearUniformisationRosatiAdjointStarStatement
import Definitions.hex_11.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyBundleBirigidSymmetric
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.canon_isBiRig : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], IsCN R → ∀ (Q : Data R) (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (P : LB (G2 G).left), Canon Q G P → IsBiRig G P := by sorry
