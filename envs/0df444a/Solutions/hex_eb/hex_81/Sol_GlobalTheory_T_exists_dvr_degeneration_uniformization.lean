-- Prove2me | solution 1 for GlobalTheory.T.exists_dvr_degeneration_uniformization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:32:11.414743+00:00
-- url     : https://prove2.me/submissions/aec499fc-7548-4694-a00a-a249f602365d

import Mathlib
import Definitions.hex_2f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrDegenerationUniformization
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_ab.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrDegenerationUniformizationStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f4.hex_4f.Thm_GlobalTheory_SmallTrait_exists_unif_trait_complex
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim GlobalTheory.SiegelTor GlobalTheory.ZM GlobalTheory.CM GlobalTheory.Models
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (x : Y.X), 1 ≤ D.p + D.q → x ∉ abLocus Y.t.G → ∃ (T : Formalism.L2.Pj.CDVR) (σ : T.V →+* ℂ) (y : Sp T.V ⟶ Y.X) (t : SAB H (Sp T.V)) (_ : SABMap t Y.t y) (P : PELUnif (maximalIdeal T.V) t) (ρ : ℂ), Function.Injective σ ∧ y (closedPoint T.V : Sp T.V) = x ∧ Nontrivial P.D.toPre.X ∧ ρ ^ 2 = -(H.d : ℂ) ∧ ∀ τ : 𝓞 E →+* ℂ, (τ H.rt = ρ → LieMult t.act (spMap σ) τ D.p) ∧ (τ H.rt ≠ ρ → LieMult t.act (spMap σ) τ D.q) := by
  first | exact @GlobalTheory.SmallTrait.exists_unif_trait_complex | exact GlobalTheory.SmallTrait.exists_unif_trait_complex | (intros; apply GlobalTheory.SmallTrait.exists_unif_trait_complex <;> assumption)
end _root_.GlobalTheory.T
