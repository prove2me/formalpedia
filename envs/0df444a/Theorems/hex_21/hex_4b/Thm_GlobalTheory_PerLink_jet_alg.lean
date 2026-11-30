-- Prove2me | Theorems.hex_21.hex_4b.Thm_GlobalTheory_PerLink_jet_alg
-- name    : GlobalTheory.PerLink.jet_alg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:18:07.693287+00:00
-- url     : https://prove2.me/theorems/214bf16e-76f7-5069-a95a-898530bca708
-- title:
--   Per Link: jet alg
-- statement:
--   The Per Link construction uses the jet alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallinePeriodEqCechDeRhamPeriod.lean#L196-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallinePeriodEqCechDeRhamPeriod.lean#L196-L207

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

theorem GlobalTheory.PerLink.jet_alg {B O : Type} [CommRing B] [Algebra ℂ B] [CommRing O] [Algebra ℂ O] (α : B →ₐ[ℂ] O) (ℓ : Ω[B⁄ℂ] →+ (Fin g → O))
    (h : ∀ (b : B) ω, ℓ (b • ω) = α b • ℓ ω) (d : Fin g → Derivation ℂ O O) (i : O →+* TrivSqZeroExt O (Fin g → O))
    (hi : ∀ x, (i x).snd = 0) {x0 x1 : TrivSqZeroExt B Ω[B⁄ℂ]} {y y0 y1 Gj κ : TrivSqZeroExt O (Fin g → O)} {G0 a0 : O}
    (s0 : i a0 + y0 = phi α ℓ h x0 + y) (s1 : Charts.tszeSec d a0 + y1 = phi α ℓ h x1 + y)
    (j0 : Gj - i G0 = y0 - κ) (j1 : Gj - Charts.tszeSec d G0 = y1 - κ) (a : Fin g) :
    ℓ (x0 - x1).snd a = d a (G0 - a0) := by sorry
