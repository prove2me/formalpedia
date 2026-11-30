-- Prove2me | solution 1 for Formalism.L2.Pj.gfp_frPt_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:04:22.648629+00:00
-- url     : https://prove2.me/submissions/6c06a798-52f5-4ce9-b453-b56dd8cb0133

import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_54.hex_ac.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfB
import Definitions.hex_d8.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfS
import Definitions.hex_17.hex_20.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPf
import Theorems.hex_b1.hex_2d.Thm_Formalism_L2_Pj_gfp_li_tri
import Theorems.hex_82.hex_ec.Thm_Formalism_L2_Pj_gfp_over_bc
import Theorems.hex_61.hex_58.Thm_Formalism_L2_Pj_gfp_basis
import Theorems.hex_b5.hex_58.Thm_Formalism_L2_Pj_gfp_bc
import Theorems.hex_a5.hex_6e.Thm_Formalism_L2_Pj_gfp_comb_iff
import Theorems.hex_8d.hex_84.Thm_Formalism_L2_Pj_gfp_eig_iff
import Theorems.hex_29.hex_15.Thm_Formalism_L2_Pj_gfp_finrank
import Theorems.hex_5a.hex_2c.Thm_Formalism_L2_Pj_gfp_gen
import Theorems.hex_cc.hex_8b.Thm_Formalism_L2_Pj_gfp_tan
import Theorems.hex_e3.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_univChartLoc
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (JetR tvec tmap eigLat IsUnivChart)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
section Gen
variable {L L' : Type} [Field L] [Field L'] [Algebra c.F L] [Algebra c.F L'] [Algebra L L']
private theorem li_bc_lemma {K K' : Type} [Field K] [Field K'] [Algebra K K'] {m n : ℕ}
    (d : Fin m → Fin n → K) (hd : LinearIndependent K d) :
    LinearIndependent K' (fun i => algebraMap K K' ∘ d i) := by
  classical
  let A : Matrix (Fin m) (Fin n) K := Matrix.of d
  have hinj : Function.Injective fun v => Matrix.vecMul v A := Matrix.vecMul_injective_iff.2 hd
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.vecMulLinear A)
    (LinearMap.ker_eq_bot.2 hinj)
  have key : ∀ v, Matrix.vecMul v (A * (LinearMap.toMatrix' g).transpose) = v := by
    intro v
    rw [← Matrix.vecMul_vecMul, Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]
    exact LinearMap.congr_fun hg v
  have hAB : A * (LinearMap.toMatrix' g).transpose = 1 := by
    ext i j
    have := congrFun (key (Pi.single i 1)) j
    simpa [Matrix.vecMul, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using this
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have hAB' : A.map (algebraMap K K') * ((LinearMap.toMatrix' g).transpose).map (algebraMap K K') = 1 := by
    rw [← Matrix.map_mul, hAB, Matrix.map_one _ (map_zero _) (map_one _)]
  have hv : Matrix.vecMul w (A.map (algebraMap K K')) = 0 := by
    funext j
    have := congrFun hw j
    simpa [Matrix.vecMul, dotProduct, A, Finset.sum_apply] using this
  have hw' : w = Matrix.vecMul (Matrix.vecMul w (A.map (algebraMap K K')))
      (((LinearMap.toMatrix' g).transpose).map (algebraMap K K')) := by
    rw [Matrix.vecMul_vecMul, hAB', Matrix.vecMul_one]
  intro i
  rw [hw', hv, Matrix.zero_vecMul]
  rfl
end Gen
end Formalism.L2.Pj
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (JetR tvec tmap eigLat IsUnivChart)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {L L' : Type} [Field L] [Field L'] [Algebra c.F L] [Algebra c.F L'] [Algebra L L']
namespace Formalism.L2.Pj
theorem _root_.solution (hT : ReciprocityTheory.ChartRestriction.G.Out.SecTwistSt)
    (htow : ∀ r : c.F, algebraMap c.F L' r = algebraMap L L' (algebraMap c.F L r))
    (x : Sp L ⟶ Xo.X) (hx0 : x ≫ Xo.s = sOf c L) (M : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Fin (Dw.mult τ) → L')
    (hdiag : ∀ τ i, M τ i i = 1) (hlow : ∀ τ i j, j < i → M τ i j = 0) :
    ∃ (y₀ : FrPt Xo c L) (y : FrPt Xo c L'), y₀.x = x ∧ y.x = spMap (algebraMap L L') ≫ x ∧
      ∀ τ i, IsCombAt y.x (fun j => spMap (dualMap (algebraMap L L')) ≫ y₀.u τ j) (M τ i) (y.u τ i) := by
  classical
  obtain ⟨n, xc, hx⟩ := ReciprocityTheory.ChartRestriction.G.Chart.univChartLoc ((Over.pullback x).obj Xo.univ.t.G)
  obtain ⟨xc', hx', hvec, htmap⟩ := gfp_bc (L' := L') hx
  let bas : ∀ τ : E →+* ℂ, Module.Basis (Fin (Dw.mult τ)) L (gfpEig (c := c) hx τ) :=
    fun τ => Module.finBasisOfFinrankEq L _ (gfp_finrank hx0 hx τ)
  let d : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Fin n → L := fun τ i => (bas τ i : Fin n → L)
  have hd : ∀ τ, LinearIndependent L (d τ) := fun τ =>
    (bas τ).linearIndependent.map' (gfpEig (c := c) hx τ).subtype (Submodule.ker_subtype _)
  have hdW : ∀ τ i, d τ i ∈ gfpEig (c := c) hx τ := fun τ i => (bas τ i).2
  let d' : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Fin n → L' := fun τ i => algebraMap L L' ∘ d τ i
  have hd' : ∀ τ, LinearIndependent L' (d' τ) := fun τ => li_bc_lemma (d τ) (hd τ)
  have hdW' : ∀ τ i, d' τ i ∈ gfpEig (c := c) hx' τ := by
    intro τ i
    have h := hdW τ i
    simp only [gfpEig, ReciprocityTheory.ChartRestriction.G.Chart.eigLat, Submodule.mem_iInf, LinearMap.mem_ker,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at h ⊢
    intro a
    simp only [d']
    rw [htmap, h a]
    funext k
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    rw [map_mul, htow]
  let e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Fin n → L' := fun τ i => ∑ j, M τ i j • d' τ j
  have heW : ∀ τ i, e τ i ∈ gfpEig (c := c) hx' τ := fun τ i =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hdW' τ j)
  have he : ∀ τ, LinearIndependent L' (e τ) := fun τ => gfp_li_tri (M τ) (hdiag τ) (hlow τ) (d' τ) (hd' τ)
  have hx0' := gfp_over_bc htow hx0
  refine ⟨⟨x, hx0, fun τ i => gfpVec x xc (d τ i), fun τ i => gfp_tan hx _,
      fun τ i => (gfp_eig_iff hx τ _).2 (hdW τ i),
      fun τ w hw hE => gfp_basis hx0 hx τ (d τ) (hd τ) (hdW τ) w hw hE,
      (gfp_gen hT x).choose, (gfp_gen hT x).choose_spec⟩,
    ⟨spMap (algebraMap L L') ≫ x, hx0', fun τ i => gfpVec _ xc' (e τ i), fun τ i => gfp_tan hx' _,
      fun τ i => (gfp_eig_iff hx' τ _).2 (heW τ i),
      fun τ w hw hE => gfp_basis hx0' hx' τ (e τ) (he τ) (heW τ) w hw hE,
      (gfp_gen hT _).choose, (gfp_gen hT _).choose_spec⟩, rfl, rfl, fun τ i => ?_⟩
  have hfun : (fun j => spMap (dualMap (algebraMap L L')) ≫ gfpVec x xc (d τ j)) =
      fun j => gfpVec (spMap (algebraMap L L') ≫ x) xc' (d' τ j) := funext fun j => (hvec _).symm
  have key := (gfp_comb_iff hx' (d' τ) (M τ i) (e τ i)).2 rfl
  rw [← hfun] at key
  exact key
end Formalism.L2.Pj
