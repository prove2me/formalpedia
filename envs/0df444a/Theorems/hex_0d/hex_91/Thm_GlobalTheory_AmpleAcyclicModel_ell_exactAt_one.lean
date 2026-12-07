-- Prove2me | Theorems.hex_0d.hex_91.Thm_GlobalTheory_AmpleAcyclicModel_ell_exactAt_one
-- name    : GlobalTheory.AmpleAcyclicModel.ell_exactAt_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T19:27:32.840749+00:00
-- url     : https://prove2.me/theorems/0d911fc0-24c9-5696-9c95-d2faedaac61e
-- title:
--   Ample Acyclic Model: ell exact At one
-- statement:
--   The Ample Acyclic Model construction uses the ell exact At one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IffAmpleVanishing.lean#L80-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IffAmpleVanishing.lean#L80-L86

import Mathlib
import Definitions.hex_72.hex_96.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianAmpleAcyclic_f14d41647592b328
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleLineBundleRelativelyAcyclic
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_64.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IffAmpleVanishing_932a67836d85ffee
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxForm (IsRelAcyclic)
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.RelAcyclicAmple
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleAcyclicModel

theorem GlobalTheory.AmpleAcyclicModel.ell_exactAt_one (H : GlobalTheory.Published.AbelianAmpleAcyclic) {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (W : WeierstrassCurve R) [W.IsElliptic] (D : Fin 2 → (WeierstrassCurve.ellPolAV W).A.left.Opens)
    (hD : ∀ i, IsAffineOpen (D i)) (hc : ⨆ i, D i = ⊤) :
    (cechLB (WeierstrassCurve.ellPolAV W).A.hom (WeierstrassCurve.ellPolAV W).L D).ExactAt 1 := by sorry
