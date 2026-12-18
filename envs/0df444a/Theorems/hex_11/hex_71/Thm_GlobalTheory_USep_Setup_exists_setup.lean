-- Prove2me | Theorems.hex_11.hex_71.Thm_GlobalTheory_USep_Setup_exists_setup
-- name    : GlobalTheory.USep.Setup.exists_setup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:32:06.798922+00:00
-- url     : https://prove2.me/theorems/1171d180-1ea3-5be7-b1f8-a798e7fe7085
-- title:
--   Setup: exists setup
-- statement:
--   The Setup construction uses the exists setup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLiftGenericFibre.lean#L325-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLiftGenericFibre.lean#L325-L396

import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_05.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSysUOver
import Definitions.hex_3f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkLiftFiniteCoverNormalLocal
import Definitions.hex_86.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftFieldPointFiniteSurjectiveAfterExtensi
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_26.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFiniteCubeInduction
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoOfIsFiniteOfUniqueLiftOfClassicalPoints
import Definitions.hex_18.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftGenericFibre
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_94.hex_7b.Thm_GlobalTheory_PsiScalUnit_exists_setup
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.USep
noncomputable section
open GlobalTheory GlobalTheory.USep GlobalTheory.USep.Setup
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.USep.Setup.exists_setup : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H), 1 ≤ Dw.p + Dw.q → ∀ (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (C : UCompact Xo c), ∀ (φ : InvFun (𝓞 E)), ∀ (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V] (Cm : GlobalTheory.UChart.MonoFam Xo c φ V), GlobalTheory.Mum.Base V → ∀ ξ : Sp V ⟶ pullback C.z (spMap C.b), Cm.y ≫ C.iF = jK V ≫ ξ → ∀ n : ℕ, n.Prime → Odd n → ∀ j₀ : ℕ, ∃ (j : ℕ) (o₁ Ω₁ : Type) (_ : CommRing o₁) (_ : Field Ω₁) (_ : Algebra o₁ Ω₁) (_ : ArithBase o₁ Ω₁) (S : ThetaSys o₁ Ω₁) (ρS : S.Real) (u : Sp (ratHull S.R) ⟶ Xo.XF c) (Mm : RatModel o₁ Ω₁) (π : Mm.Z ⟶ C.Z) (z₁ : Mm.Z) (ζ : Sp (Mm.Z.presheaf.stalk z₁) ⟶ pullback C.z (spMap C.b)) (V₁ : Type) (_ : CommRing V₁) (_ : IsDomain V₁) (_ : IsLocalRing V₁) (ρ₁ : V →+* V₁) (ev₁ : Mm.Z.presheaf.stalk z₁ →+* V₁) (D₁ : DegPre V₁) (_ : IsPullDeg ρ₁ Cm.P.D.toPre D₁) (r : Fin Cm.m → V₁) (Cb : Type) (bs : Cb → (𝟙_ (Over (Sp V₁)) ⟶ D₁.P.A)), j₀ ≤ j ∧ S.Big ∧ ρS.n = n ∧ S.r * S.N = (n ^ j) ^ 2 ∧ UOver Xo c ρS.P (toRat S.R) u ∧ (∀ w, (spMap (ratHull S.R).val.toRingHom ≫ u) w ∈ genericPoints (Xo.XF c)) ∧ Mm.pt ≫ π = spMap (ratHull S.R).val.toRingHom ≫ u ≫ C.i ∧ IsCov C π z₁ ζ ∧ GlobalTheory.Mum.Base V₁ ∧ Function.Injective ρ₁ ∧ ρ₁.Finite ∧ IsLocalHom ev₁ ∧ spMap ev₁ ≫ ζ = spMap ρ₁ ≫ ξ ∧ (∀ k, r k ^ 2 = ρ₁ (Cm.s k)) ∧ Finite Cb ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (x : Sp K ⟶ Sp V₁) (p : Over.mk x ⟶ D₁.P.A), p ^ ((n ^ j) ^ 2) = 1 → ∃ c', p = toUnit _ ≫ bs c' := by sorry
