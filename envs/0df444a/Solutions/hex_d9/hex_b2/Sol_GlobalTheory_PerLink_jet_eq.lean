-- Prove2me | solution 1 for GlobalTheory.PerLink.jet_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:46:46.788054+00:00
-- url     : https://prove2.me/submissions/48b98ab4-16fc-4539-9222-7be62d6d0c0f

import Mathlib
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_a1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPreimageValueRulesStatement
import Definitions.hex_bd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedOneFormEvaluationRulesStatement
import Definitions.hex_9c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallinePeriodEqCechDeRhamPeriod
import Theorems.hex_f1.hex_e9.Thm_GlobalTheory_PerLink_ev0
import Theorems.hex_71.hex_55.Thm_GlobalTheory_PerLink_ev1
import Theorems.hex_21.hex_4b.Thm_GlobalTheory_PerLink_jet_alg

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer GlobalTheory.AnPer GlobalTheory.CatCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PerLink
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g)
attribute [local instance] opModule isCentralScalar_kaehler isScalarTower_kaehler
set_option maxHeartbeats 1600000
namespace GlobalTheory.PerLink
theorem _root_.solution (f : Z1 (O (dp0 ℂ) (str A))) (U : A.left.affineOpens) (ℓ : Ω[Sec (str A) U.1⁄ℂ] →+ (Fin g → Hol (W u U.1)))
    (h : ∀ b ω, ℓ (b • ω) = valHom u U.1 b • ℓ ω)
    (hD : ∀ b a, ℓ (KaehlerDifferential.D ℂ _ b) a = dw a (valHom u U.1 b)) (G0 : Hol (W u U.1)) (Gj κ : TrivSqZeroExt (Hol (W u U.1)) (Fin g → Hol (W u U.1)))
    (j0 : Gj - i0 u U G0 = (show TrivSqZeroExt (Hol (W u U.1)) (Fin g → Hol (W u U.1)) from evc u f (Charts.jet0 (K := ch u) U)) - κ)
    (j1 : Gj - Charts.tszeSec dw G0 = (show TrivSqZeroExt (Hol (W u U.1)) (Fin g → Hol (W u U.1)) from evc u f (Charts.jet1 (K := ch u) U)) - κ) (a : Fin g) :
    ℓ (connForm f (affPt (str A) U) (affPt_w _ U)) a = dw a (G0 - eva u f U) := by
  exact jet_alg (valHom u U.1) ℓ h dw (i0 u U) (fun _ => rfl) (ev0 u f U ℓ h) (ev1 u f U ℓ h hD) j0 j1 a
end GlobalTheory.PerLink
