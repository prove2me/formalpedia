-- Prove2me | solution 1 for GlobalTheory.HeckeFrameShift.shift_core
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:49:42.640467+00:00
-- url     : https://prove2.me/submissions/b2ae3706-6d33-4bf6-9f04-140561d9feb2

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_43.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFrameOfRealizationModels
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_cf.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LatticeSpanMembership
import Definitions.hex_a7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermFormEqOfImSpan
import Theorems.hex_e5.hex_eb.Thm_Formalism_IndefR_FWT_res_embLL
import Theorems.hex_d6.hex_28.Thm_GlobalTheory_HeckeFrameShift_archM_fin
import Theorems.hex_fa.hex_c5.Thm_GlobalTheory_HeckeFrameShift_archM_mul
import Theorems.hex_b5.hex_be.Thm_GlobalTheory_HeckeFrameShift_archM_rat
import Theorems.hex_6f.hex_a5.Thm_GlobalTheory_HeckeFrameShift_herm_neg_transpose
import Theorems.hex_bf.hex_b7.Thm_GlobalTheory_HeckeFrameShift_perFr_of_mat
import Theorems.hex_4a.hex_42.Thm_GlobalTheory_HeckeFrameShift_unitary_of_mt
import Theorems.hex_28.hex_9d.Thm_GlobalTheory_HolDict_BaseFrame_baseFrT_of_tieIn
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.Datum Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Collected
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
end Collected
end Formalism.IndefR.FWT
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.Links
section Twist
variable {K : Type} [Field K]
end Twist
end Formalism.IndefR.Links
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj Formalism.IndefR.Datum ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HeckeFrameShift
open NumberField ReciprocityTheory.ChartRestriction.G.FD Matrix GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalLatticeThetaValues Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped ComplexConjugate TensorProduct
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F}
  {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
theorem solution (hMod : R.IsModels) (hTie : TieIn T R κ v₀) (i : Fin D.R.m) (σ : T.Q.c.F →+* ℂ) (hσ : σ = T.σ₀)
    (hV : T.V ((i : ℕ) + 1) σ = Wc D i)
    {P : Formalism.L2.DIV.Pl D.host.E} {p k : ℕ} {α : GA D (Wc D i)} {Rc : Finset (GA D (Wc D i))}
    (hS : IsUnitaryHeckeOperatorSplitPrimeData T R i P p k α Rc) (h : GA D (Wc D i)) {a : GA D (Wc D i)} (ha : a ∈ Rc)
    {γ : GA D (Wc D i)} (hfr : FrAt (R.MW i (sg0 D A)) R.θ (rank_Wc i) (dictW T i σ hV) γ h)
    {γ' : GA D (Wc D i)} (hfr' : FrAt (R.MW i (sg0 D A)) R.θ (rank_Wc i) (dictW T i σ hV) γ' (h * a))
    {M : Matrix (Fin (Wc D i).rank) (Fin (Wc D i).rank) D.host.E}
    (hM : Formalism.L2.Theta.mt (Wc D i) (γ * γ'⁻¹) = M.map (Formalism.L2.Theta.incA D)) :
    (∀ (u : Fin D.R.r → D.host.E) (τ : D.host.E →+* ℂ) (j : ℕ),
      perFr ((T.U ((i : ℕ) + 1) σ).X (dictW T i σ hV (h * a)).1) (dictW T i σ hV (h * a)).2 u τ j = perFr ((T.U ((i : ℕ) + 1) σ).X (dictW T i σ hV h).1) (dictW T i σ hV h).2 ((Matrix.reindex (finCongr (rank_Wc i)) (finCongr (rank_Wc i)) M) *ᵥ u) τ j) ∧
    (∀ u w : Fin D.R.r → D.host.E, herm ((T.U ((i : ℕ) + 1) σ).X (dictW T i σ hV h).1).Gm ((Matrix.reindex (finCongr (rank_Wc i)) (finCongr (rank_Wc i)) M) *ᵥ u) ((Matrix.reindex (finCongr (rank_Wc i)) (finCongr (rank_Wc i)) M) *ᵥ w) = herm ((T.U ((i : ℕ) + 1) σ).X (dictW T i σ hV h).1).Gm u w) ∧
    ((T.U ((i : ℕ) + 1) σ).X (dictW T i σ hV (h * a)).1).Gm = ((T.U ((i : ℕ) + 1) σ).X (dictW T i σ hV h).1).Gm ∧ ((T.U ((i : ℕ) + 1) σ).X (dictW T i σ hV (h * a)).1).ξ0 = ((T.U ((i : ℕ) + 1) σ).X (dictW T i σ hV h).1).ξ0 := by
  have e : res T (sg0 D A) = T.σ₀ := by
    rw [show sg0 D A = D.what₂.embLL from sgAt_mk _ R.hv0]
    exact res_embLL T hTie.alg hTie.laws.pins.2.2.1
  have hg : GoodEmb T.Q.c (res T (sg0 D A)) := e ▸ T.toCore.good_σ₀
  obtain rfl : σ = res T (sg0 D A) := hσ.trans e.symm
  have hB0 := (GlobalTheory.HolDict.BaseFrame.baseFrT_of_tieIn D G Pl0 T0 A T R κ v₀ hMod hTie i _ hg hV).1
  have hB : ∀ c t, t ∈ ((T.U ((i : ℕ) + 1) (res T (sg0 D A))).X c).Ψ → ∃ ρ, t = tauE D ρ := fun c t ht => (hB0 c t).1 ht
  have hj : InR D ((i : ℕ) + 1) := ⟨Nat.le_add_left _ _, i.2⟩
  have hU := hTie.laws.unf _ hj _ hg
  obtain ⟨hr, hmod⟩ := hTie.laws.modelW _ hj _ hg
  have hr0 := rank_Wc i
  set N : Matrix (Fin D.R.r) (Fin D.R.r) D.host.E := Matrix.reindex (finCongr hr0) (finCongr hr0) M with hN
  set Gr : Matrix (Fin D.R.r) (Fin D.R.r) D.host.E := Matrix.reindex (finCongr hr0) (finCongr hr0) (Wc D i).gram with hGr
  have hGm : ∀ c, ((T.U ((i : ℕ) + 1) (res T (sg0 D A))).X c).Gm = -Grᵀ := fun c => by
    rw [(hmod c).1]
    have key : ∀ (W : HSp D) (hW : W = Wc D i) (hr' : W.rank = D.R.r),
        -(Matrix.reindex (finCongr hr') (finCongr hr') W.gram)ᵀ = -Grᵀ := by
      rintro W rfl hr'
      rfl
    exact key _ hV hr
  obtain ⟨hun, hdet⟩ := unitary_of_mt hM
  have hNu : Nᴴ * Gr * N = Gr := by
    simp only [hN, hGr, Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hun]
  have hNd : IsUnit N.det := by rw [hN, Matrix.det_reindex_self]; exact hdet
  have hherm : ∀ c (u w : Fin D.R.r → D.host.E), herm ((T.U ((i : ℕ) + 1) (res T (sg0 D A))).X c).Gm (N *ᵥ u) (N *ᵥ w) = herm ((T.U ((i : ℕ) + 1) (res T (sg0 D A))).X c).Gm u w := by
    intro c u w
    rw [hGm, herm_neg_transpose, herm_neg_transpose, Matrix.star_mulVec, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, ← Matrix.mul_assoc, hNu]
  have hin : a ∈ GfC (Wc D i) := by
    obtain ⟨k₁, k₂, rfl⟩ := hS.2.2.2.2.2.2.1 a ha
    obtain ⟨_e, _ϖ, _h1, _h2, _h3, hα⟩ := hS.2.2.2.2.2.1
    exact mul_mem (mul_mem k₁.2.1 hα.1) k₂.2.1
  have hΨ : ∀ t, t ∈ ((T.U ((i : ℕ) + 1) (res T (sg0 D A))).X (dictW T i _ hV h).1).Ψ ↔ t ∈ ((T.U ((i : ℕ) + 1) (res T (sg0 D A))).X (dictW T i _ hV (h * a)).1).Ψ :=
    fun t => by rw [(hU.2.1 _).2 t, (hU.2.1 _).2 t]
  have hx : ∀ t (ht : t ∈ ((T.U ((i : ℕ) + 1) (res T (sg0 D A))).X (dictW T i _ hV h).1).Ψ), mat (dictW T i _ hV h).2 ⟨t, ht⟩ =
      N.map t * mat (dictW T i _ hV (h * a)).2 ⟨t, (hΨ t).1 ht⟩ := by
    intro t ht
    obtain ⟨ρ, hρ⟩ := hB _ t ht
    rw [hfr ρ ⟨t, ht⟩ hρ, hfr' ρ _ hρ, hρ]
    have e1 : γ * h = (γ * γ'⁻¹) * (γ' * (h * a)) * a⁻¹ := by group
    rw [e1, archM_mul, archM_mul, archM_fin _ _ (inv_mem hin), Matrix.mul_one,
      archM_rat hM (hMod.inf ρ), Matrix.mul_assoc]
    simp only [hN, Matrix.reindex_apply]
    rw [← Matrix.submatrix_mul_equiv _ _ _ (finCongr hr0).symm _]
    rfl
  refine ⟨fun u τ j => (perFr_of_mat _ _ hΨ ((hU.2.1 _).1.trans (hU.2.1 _).1.symm) ((hGm _).trans (hGm _).symm) N hNd
    (hherm _) _ _ hx u τ j).symm, hherm _, (hGm _).trans (hGm _).symm, (hmod _).2.trans (hmod _).2.symm⟩
