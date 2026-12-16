-- Prove2me | solution 1 for GlobalTheory.Mum.GalEq.galEqN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:40:50.626876+00:00
-- url     : https://prove2.me/submissions/a7b77afe-938b-4242-ac89-d6834558bbed

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_65.hex_fc.Thm_GlobalTheory_IntegralJets_one_le_pow
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_e6.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_H1_JetApproximation_one_le_pow
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Mum
attribute [instance] UCover.grp UCover.comm
attribute [instance] Secs.grp
namespace GlobalTheory.Mum
namespace GalEq
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {A : PolAV (Sp (FractionRing R))}
    {lab : Labels D A} (h : GalEq lab) {n : ℕ} (hn : 0 < n) : GalEqN n lab :=
  fun σ j => h σ _ (Nat.one_le_pow _ _ hn)
end GalEq
end GlobalTheory.Mum
