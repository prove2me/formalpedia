-- Prove2me | Theorems.hex_1a.hex_90.Thm_GlobalTheory_CompanionTheory_GroupLaw_bi_of_fam
-- name    : GlobalTheory.CompanionTheory.GroupLaw.bi_of_fam
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T05:22:51.150151+00:00
-- url     : https://prove2.me/theorems/1a900f3a-192b-5a9d-b37d-08424d078e92
-- title:
--   Group Law: bi of fam
-- statement:
--   The Group Law construction uses the bi of fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BilinearStatementWithDescentHypotheses.lean#L550-L575
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BilinearStatementWithDescentHypotheses.lean#L550-L575

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechTripleRestrictCompositeInjectiveSecond
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_79.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BilinearStatementWithDescentHypotheses
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj KaehlerDifferential
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GroupLaw
variable {R : Type} [CommRing R]
variable (A : Over (Sp R)) [GrpObj A]
variable {A}

theorem GlobalTheory.CompanionTheory.GroupLaw.bi_of_fam {Y : Over (Sp R)} {J : Type} [Finite J] (f : J → (Y ⟶ A)) (m p q : J)
    (sY : Stein (OAff Y.hom)) (pY : Par (OAff Y.hom))
    (hO : Function.Bijective fun x : HO1 A.hom × HO1 A.hom ↦ PO (f p) x.1 + PO (f q) x.2)
    (hF : Function.Bijective fun x : GlobForm A.hom × GlobForm A.hom ↦ PF (f p) x.1 + PF (f q) x.2)
    (mO : ∀ c, PO (f m) c = PO (f p) c + PO (f q) c) (mF : ∀ c, PF (f m) c = PF (f p) c + PF (f q) c)
    (mH : ∀ c, PH (f m) c = PH (f p) c + PH (f q) c) : Bi (OAff A.hom) := by sorry
