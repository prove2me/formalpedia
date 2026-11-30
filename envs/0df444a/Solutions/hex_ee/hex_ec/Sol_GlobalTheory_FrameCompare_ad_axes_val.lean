-- Prove2me | solution 1 for GlobalTheory.FrameCompare.ad_axes_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:14:36.275235+00:00
-- url     : https://prove2.me/submissions/635b537c-739e-4dbc-8769-57a2797a1969

import Mathlib
import Definitions.hex_4d.hex_58.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_SymmetricAdjointUnits
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_de.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecondCubicalLawIffClause
import Theorems.hex_a4.hex_f9.Thm_GlobalTheory_FrameCompare_pp_zero
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_a7.hex_34.Thm_GlobalTheory_FrameBiextId_ac0
import Theorems.hex_24.hex_c4.Thm_GlobalTheory_FrameBiextId_dict_ad
import Theorems.hex_bc.hex_6b.Thm_GlobalTheory_FrameBiextId_dict_ax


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
open GlobalTheory GlobalTheory.FrameCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD GlobalTheory.FrameBiextId
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw)
open MvPolynomial (X)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} (t : SAB H X0)
variable {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) {d : ℕ}

variable {t x0} {j : JetPts t.G x0 d} (e : FrameFam t.G x0 t.PP.L j)
variable (t)
variable {t} {x : ∀ m, jOG x0 d m 1 ⟶ t.G} {e' : ∀ m, FrTyG t x0 d x m} {G : FGLaw S d} {A : Germ.OAct (𝓞 E) G}
  (hz : ∀ m, homAt x0 (jetAug : Jet S (Fin 1 × Fin d) m →ₐ[S] S) ≫ x m = 1)
include hz
namespace GlobalTheory.FrameCompare
theorem _root_.solution (hax : FrAxes t x0 d x e') {a : 𝓞 E} {wL : AdTy t a} {ad : PS S 2 d}
    (h : AdClause t x0 d x e' A.act a wL ad) {n m : ℕ} {y : (jOG x0 d m n).left}
    {J : ((jOG x0 d m n).left ⟶ t.G.left) → t.PP.L.ι} (hJ : Good t.PP.L y J) (u : Q S d n) :
    VV m y (E2 ad u 0) = (val₂ wL y J (PP m x u) 1).val ∧ VV m y (E2 ad 0 u) = (val₂ wL y J 1 (PP m x u)).val := by
  obtain ⟨U, h₁, h₂⟩ := h m
  have k₁ := dict_ad (ad := fun _ => ad) hJ a wL U h₁ h₂ u 0
  have k₂ := dict_ad (ad := fun _ => ad) hJ a wL U h₁ h₂ 0 u
  rw [ac0, (dict_ax hJ hax _).2, (dict_ax hJ hax _).2, pp_zero hz, inv_one, _root_.mul_one, _root_.mul_one] at k₁
  rw [ac0, (dict_ax hJ hax _).1, (dict_ax hJ hax _).1, pp_zero hz, inv_one, _root_.mul_one, _root_.mul_one] at k₂
  exact ⟨k₁, k₂⟩
end GlobalTheory.FrameCompare
