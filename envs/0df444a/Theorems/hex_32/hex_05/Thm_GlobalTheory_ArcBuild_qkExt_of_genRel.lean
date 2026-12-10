-- Prove2me | Theorems.hex_32.hex_05.Thm_GlobalTheory_ArcBuild_qkExt_of_genRel
-- name    : GlobalTheory.ArcBuild.qkExt_of_genRel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T09:44:54.87508+00:00
-- url     : https://prove2.me/theorems/3205de2e-9fc1-5106-a614-46b7e349f6e1
-- title:
--   Arc Build: qk Ext of gen Rel
-- statement:
--   The Arc Build construction uses the qk Ext of gen Rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DvrArcExtensionValuation.lean#L48-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DvrArcExtensionValuation.lean#L48-L94

import Mathlib
import Definitions.hex_99.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmIdempotentAddStarEqOne
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_ef.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRationalPair
import Definitions.hex_83.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrArcExtensionValuation
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.TorRef
open ReciprocityTheory.ChartRestriction.G.DVR
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ArcBuild
open GlobalTheory.TauTwist
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  {T : CDVR} {t : SAB H (Sp T.V)}
attribute [local instance] GlobalTheory.TorusExt.gtGroup

theorem GlobalTheory.ArcBuild.qkExt_of_genRel (P : PELUnif (maximalIdeal T.V) t) {ϖ : T.V} (hϖ : Irreducible ϖ) {k : ℕ}
    (hk : ∀ a a', (k : ℤ) ∣ beF P hϖ a a') (F : Type) [Field F] [Algebra (FractionRing T.V) F]
    (r : QkPt P.D.toPre (FractionRing T.V) k) (q₀ : QkPt (D0 P hϖ) F k) (q : QkPt P.D.toPre F k)
    (hext : QkExt (algebraMap _ F) (letI := H.starRing; qkScale (cmIdempotent_add_star_eq_one (H := H)) (isScalarForm_tF P hϖ)
      (psiRel0 P hϖ) (isRootForm_rF P hϖ hk) (D0 P hϖ).psi_gen r) q₀)
    (hqy : q.y = q₀.y)
    (hgen : ∀ z, GenRel (isoPullId (idIso P.D.toPre.P.L) rfl) (q.g.s z) (q₀.g.s z)
      ((algebraMap (FractionRing T.V) F (algebraMap T.V (FractionRing T.V) ϖ)) ^ (beF P hϖ q₀.y z / k))) :
    QkExt (algebraMap _ F) r q := by sorry
