-- Prove2me | solution 1 for GlobalTheory.HeckeFrameShift.frame_shift_witness
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:02:07.936064+00:00
-- url     : https://prove2.me/submissions/e53a6a70-0c6a-4681-ba19-4316aa1502f3

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_43.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFrameOfRealizationModels
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_cf.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LatticeSpanMembership
import Definitions.hex_a7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermFormEqOfImSpan
import Theorems.hex_6c.hex_c7.Thm_GlobalTheory_HeckeFrameShift_hm_eq_of_shift
import Theorems.hex_76.hex_da.Thm_GlobalTheory_HeckeFrameShift_perVec_of_perFr
import Theorems.hex_c3.hex_2d.Thm_GlobalTheory_HeckeFrameShift_shift_core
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj Formalism.IndefR.Datum ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.HeckeFrameShift
open NumberField ReciprocityTheory.ChartRestriction.G.FD Matrix GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalLatticeThetaValues Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped ComplexConjugate TensorProduct
section Shift
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F}
  {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
theorem perFr_shift (hMod : R.IsModels) (hTie : TieIn T R κ v₀) (i : Fin D.R.m) (σ : T.Q.c.F →+* ℂ) (hσ : σ = T.σ₀)
    (hV : T.V ((i : ℕ) + 1) σ = Wc D i)
    {P : Formalism.L2.DIV.Pl D.host.E} {p k : ℕ} {α : GA D (Wc D i)} {Rc : Finset (GA D (Wc D i))}
    (hS : IsUnitaryHeckeOperatorSplitPrimeData T R i P p k α Rc) (h : GA D (Wc D i)) {a : GA D (Wc D i)} (ha : a ∈ Rc)
    {γ : GA D (Wc D i)} (hfr : FrAt (R.MW i (sg0 D A)) R.θ (rank_Wc i) (dictW T i σ hV) γ h)
    {γ' : GA D (Wc D i)} (hfr' : FrAt (R.MW i (sg0 D A)) R.θ (rank_Wc i) (dictW T i σ hV) γ' (h * a))
    {M : Matrix (Fin (Wc D i).rank) (Fin (Wc D i).rank) D.host.E}
    (hM : Formalism.L2.Theta.mt (Wc D i) (γ * γ'⁻¹) = M.map (Formalism.L2.Theta.incA D))
    (v : Fin (Wc D i).rank → D.host.E) (τ : D.host.E →+* ℂ) (j : ℕ) :
    perFr ((T.U ((i : ℕ) + 1) σ).X (dictW T i σ hV (h * a)).1) (dictW T i σ hV (h * a)).2 (fun m => v (Fin.cast (rank_Wc i).symm m)) τ j =
      perFr ((T.U ((i : ℕ) + 1) σ).X (dictW T i σ hV h).1) (dictW T i σ hV h).2 (fun m => (M *ᵥ v) (Fin.cast (rank_Wc i).symm m)) τ j := by
  rw [(shift_core hMod hTie i σ hσ hV hS h ha hfr hfr' hM).1]
  congr 1
  funext m
  simp only [Matrix.reindex_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  exact Equiv.sum_comp (finCongr (rank_Wc i)).symm (fun n => M (Fin.cast (rank_Wc i).symm m) n * v n)
end Shift
end GlobalTheory.HeckeFrameShift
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
    (hM : Formalism.L2.Theta.mt (Wc D i) (γ * γ'⁻¹) = M.map (Formalism.L2.Theta.incA D))
    (hx : (dictW T i σ hV h).2 ∈ ((T.U ((i : ℕ) + 1) σ).X (dictW T i σ hV h).1).dom)
    (hx' : (dictW T i σ hV (h * a)).2 ∈ ((T.U ((i : ℕ) + 1) σ).X (dictW T i σ hV (h * a)).1).dom)
    (Wt : UnfAt (T.U ((i : ℕ) + 1) σ) (dictW T i σ hV h).1 ⟨(dictW T i σ hV h).2, hx⟩) (Y : UnitAt Wt)
    (Wt' : UnfAt (T.U ((i : ℕ) + 1) σ) (dictW T i σ hV (h * a)).1 ⟨(dictW T i σ hV (h * a)).2, hx'⟩) (Y' : UnitAt Wt')
    (he : ∀ (j : Fin Wt'.g) (j' : Fin Wt.g), (j : ℕ) = j' → Wt'.e j = Wt.e j') :
    (∀ (v : Fin (Wc D i).rank → D.host.E) (τ : D.host.E →+* ℂ) (j : ℕ),
      perFr ((T.U ((i : ℕ) + 1) σ).X (dictW T i σ hV (h * a)).1) (dictW T i σ hV (h * a)).2 (fun m => v (Fin.cast (rank_Wc i).symm m)) τ j =
        perFr ((T.U ((i : ℕ) + 1) σ).X (dictW T i σ hV h).1) (dictW T i σ hV h).2 (fun m => (M *ᵥ v) (Fin.cast (rank_Wc i).symm m)) τ j) ∧
    (∀ (v : Fin (Wc D i).rank → D.host.E) (j : Fin Wt'.g) (j' : Fin Wt.g), (j : ℕ) = j' →
      perVec Wt' (fun m => v (Fin.cast (rank_Wc i).symm m)) j =
        perVec Wt (fun m => (M *ᵥ v) (Fin.cast (rank_Wc i).symm m)) j') ∧
    ∀ (j₁ j₂ : Fin Wt'.g) (j₁' j₂' : Fin Wt.g), (j₁ : ℕ) = j₁' → (j₂ : ℕ) = j₂' → Y'.Hm j₁ j₂ = Y.Hm j₁' j₂' := by
  obtain ⟨hcore, hherm, hG, hξ⟩ := shift_core hMod hTie i σ hσ hV hS h ha hfr hfr' hM
  have hfr0 := perFr_shift hMod hTie i σ hσ hV hS h ha hfr hfr' hM
  exact ⟨hfr0, fun v j j' hj => perVec_of_perFr Wt Wt' he _ _ (hfr0 v) j j' hj,
    hm_eq_of_shift Wt Y Wt' Y' _ (fun u j j' hj => perVec_of_perFr Wt Wt' he _ _ (hcore u) j j' hj) hherm hG hξ⟩
