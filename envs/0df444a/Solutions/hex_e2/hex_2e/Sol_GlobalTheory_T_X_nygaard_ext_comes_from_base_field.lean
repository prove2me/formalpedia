-- Prove2me | solution 1 for GlobalTheory.T.X_nygaard_ext_comes_from_base_field
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:30:46.124358+00:00
-- url     : https://prove2.me/submissions/4d8ad033-2ff5-4c5e-81f4-1a630f403620

import Mathlib
import Definitions.hex_0b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XNygaardExtComesFromBaseField
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictJumps
import Definitions.hex_a3.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XNygaardExtComesFromBaseFieldStatement
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Theorems.hex_50.hex_21.Thm_GlobalTheory_Cyc_norm_unit_zpow_sub_one
import Theorems.hex_33.hex_c0.Thm_GlobalTheory_HWL_TensorWitt_main
import Theorems.hex_68.hex_0b.Thm_GlobalTheory_NL_BaseField_act_fwd
import Theorems.hex_0e.hex_4d.Thm_GlobalTheory_NL_BaseField_ioE_mem
import Theorems.hex_d6.hex_85.Thm_GlobalTheory_NL_BaseField_io_mem
import Theorems.hex_eb.hex_03.Thm_GlobalTheory_NL_BaseField_isBaseChange_span
import Theorems.hex_ca.hex_86.Thm_GlobalTheory_NL_BaseField_jD_bwd
import Theorems.hex_48.hex_50.Thm_GlobalTheory_NL_BaseField_jD_mem_sit
import Theorems.hex_43.hex_cd.Thm_GlobalTheory_NL_BaseField_jD_smulA
import Theorems.hex_24.hex_1f.Thm_GlobalTheory_NL_BaseField_ker_transfer
import Theorems.hex_9d.hex_a8.Thm_GlobalTheory_NL_BaseField_map_id_comm
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_NL_BaseField_map_id_smul
import Theorems.hex_66.hex_21.Thm_GlobalTheory_NL_BaseField_map_id_symm
import Theorems.hex_97.hex_89.Thm_GlobalTheory_NL_BaseField_sep_of_hausdorff
import Theorems.hex_52.hex_0c.Thm_GlobalTheory_NL_CycRing_rings_cyclotomic
import Theorems.hex_09.hex_d3.Thm_GlobalTheory_NL_Expansion_levLaws
import Theorems.hex_c4.hex_df.Thm_GlobalTheory_NL_FrobeniusMatrixUniqueness_basis_of_freeA
import Theorems.hex_ac.hex_0a.Thm_GlobalTheory_NL_FrobeniusMatrixUniqueness_le_of_X_pow_smul_le
import Theorems.hex_b7.hex_40.Thm_GlobalTheory_NL_IoXQ_main
import Theorems.hex_9a.hex_3a.Thm_GlobalTheory_NL_N_basis
import Theorems.hex_09.hex_b6.Thm_GlobalTheory_NL_WDiv_weierstrass_dense
import Theorems.hex_39.hex_16.Thm_GlobalTheory_NL_WachMat_X_pow_dvd_of_rescale
import Theorems.hex_78.hex_3a.Thm_GlobalTheory_NL_WachMat_X_pow_dvd_rescale
import Theorems.hex_72.hex_da.Thm_GlobalTheory_NL_WachMat_dvd_map_of_pow_smul_eq
import Theorems.hex_e7.hex_b4.Thm_GlobalTheory_NL_WachMat_pow_smul_eq
import Theorems.hex_08.hex_b5.Thm_GlobalTheory_NL_lev_at_root_of_unity
import Theorems.hex_4d.hex_8a.Thm_GlobalTheory_Per_TiedRestrict_restrict_crys_deRham
import Theorems.hex_15.hex_11.Thm_GlobalTheory_T_wachFreeLattice_eq_wachLattice_invert_X
import Theorems.hex_83.hex_6b.Thm_GlobalTheory_WachTensor_descends
import Theorems.hex_55.hex_26.Thm_GlobalTheory_WachTensor_exists_basis_jD
import Theorems.hex_87.hex_fb.Thm_P2M_GlobalTheory_Cyc__root_sub_one_not_unit_ed90f7d6c55e
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.WachTensor
noncomputable section
namespace GlobalTheory.NL.BaseField
section Generic
variable {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
    {Qp K₀ K K₀' K' : Type} [Field Qp] [Field K₀] [Field K] [Field K₀'] [Field K']
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    [Algebra Qp K₀'] [Algebra Qp K'] [Algebra K₀' K'] [IsScalarTower Qp K₀' K']
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    [Algebra K₀' B] [IsScalarTower Qp K₀' B] [Algebra K₀' BdR] [Algebra K' BdR] [IsScalarTower Qp K' BdR]
    [IsScalarTower K₀' K' BdR] [IsScalarTower Qp K₀' BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {PD' : PeriodData G' Qp K₀' K' B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n n' : ℕ}
    {W : LocWach PD LL O v n} {W' : LocWach PD' LL O v n'} {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {gR' : G' → (RW →ₐ[O] RW)}
    {πA : RA} (E : EtTie W RA RW inclR φR gR πA) (E' : EtTie W' RA RW inclR φR gR' πA)
theorem N_eq (T : LocLat G Qp LL O) (T' : LocLat G' Qp LL O) (e : ↥T'.L.T ≃ₗ[O] ↥T.L.T)
    (hT : IsCrys PD T.ρ) (h10 : p10 W' T') {r : ℕ} (b : Module.Basis (Fin r) (LetA O n) ↥(W.N T))
    (hinj : Function.Injective E'.ioE)
    (hA : ∀ a, ∃ a', E'.io a' = E.io a) (hA' : ∀ a', ∃ a, E.io a = E'.io a')
    (hE : ∀ x, ∃ x', E'.ioE x' = E.ioE x) (hQ : E'.io W'.Q = E.io W.Q)
    (hD : ∀ x, ∃ x', TensorProduct.map (LinearMap.id : RW →ₗ[O] RW) e.toLinearMap (E'.jD T' x') = E.jD T x)
    (hD' : ∀ x', ∃ x, E.jD T x = TensorProduct.map (LinearMap.id : RW →ₗ[O] RW) e.toLinearMap (E'.jD T' x'))
    (hG : ∀ g' : G', ∃ g : G, gR g = gR' g' ∧ ∀ t, e (T'.actT g' t) = T.actT g (e t)) :
    TensorProduct.map (LinearMap.id : RW →ₗ[O] RW) e.toLinearMap '' (E'.jD T' '' (W'.N T' : Set (W'.DD T'))) =
      E.jD T '' (W.N T : Set (W.DD T)) := by
  let J : W'.DD T' →ₗ[O] TW RW T :=
    (TensorProduct.map (LinearMap.id : RW →ₗ[O] RW) e.toLinearMap) ∘ₗ E'.jD T'
  have hJ : ∀ x, TensorProduct.map (LinearMap.id : RW →ₗ[O] RW) e.toLinearMap (E'.jD T' x) = J x := fun _ => rfl
  simp only [hJ] at hD hD'
  have Jinj : Function.Injective J := fun x y h => E'.jD_inj T' (by
    rw [← map_id_symm e (E'.jD T' x), hJ, h, ← hJ, map_id_symm])
  have JE : ∀ (c : W'.EE) x, J (c • x) = E'.ioE c • J x := fun c x => by
    rw [← hJ, E'.jD_smul, map_id_smul, hJ]
  have JA : ∀ (c : LetA O n') x, J (c • x) = inclR (E'.io c) • J x := fun c x => by
    rw [← hJ, jD_smulA, map_id_smul, hJ]
  have Jφ : ∀ x, J (W'.φD T' x) = TWmap φR T (J x) := fun x => by
    rw [← hJ, E'.jD_φ, TWmap, map_id_comm e.toLinearMap _ LinearMap.id LinearMap.id (fun _ => rfl), hJ, TWmap]
  choose ψ hψ using hD
  choose θ hθ using hA
  choose θ' hθ' using hA'
  choose θE hθE using hE
  obtain ⟨C, hC⟩ := exists_basis_jD E T ((W.N_base T hT).basis b)
  have hb : ∀ j, (W.N_base T hT).basis b j = (b j : W.DD T) := fun j => by
    rw [IsBaseChange.basis_apply b (W.N_base T hT) j]; rfl
  have hli : LinearIndependent W'.EE fun j => ψ (b j : W.DD T) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h1 := congrArg J hc
    simp only [map_sum, JE, hψ, map_zero, ← hb, ← hC] at h1
    exact hinj ((Fintype.linearIndependent_iff.1 C.linearIndependent _ h1 j).trans (map_zero _).symm)
  have hsp : ⊤ ≤ Submodule.span W'.EE (Set.range fun j => ψ (b j : W.DD T)) := by
    intro y _
    obtain ⟨x, hx⟩ := hD' y
    refine (Submodule.mem_span_range_iff_exists_fun _).2
      ⟨fun j => θE (((W.N_base T hT).basis b).repr x j), Jinj ?_⟩
    rw [← hx]
    conv_rhs => rw [← ((W.N_base T hT).basis b).sum_repr x]
    simp only [map_sum, JE, E.jD_smul, hθE, hψ, hb]
  let c := Module.Basis.mk hli hsp
  have hc : ∀ j, J (c j) = E.jD T (b j : W.DD T) := fun j => by rw [Module.Basis.mk_apply, hψ]
  have hliA : LinearIndependent (LetA O n') c := by
    refine c.linearIndependent.restrict_scalars fun x y h => W'.EE_inj ?_
    simpa [Algebra.smul_def] using h
  have hmem : ∀ y, y ∈ Submodule.span (LetA O n') (Set.range c) ↔ ∃ x ∈ W.N T, E.jD T x = J y := by
    intro y
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨∑ j, θ' (a j) • (b j : W.DD T), Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (b j).2, ?_⟩
      simp only [map_sum, JA, jD_smulA, hθ', hc]
    · rintro ⟨x, hx, hy⟩
      refine ⟨fun j => θ (b.repr ⟨x, hx⟩ j), Jinj ?_⟩
      have h1 := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
      rw [← hy]
      conv_rhs => rw [show x = _ from h1.symm]
      simp only [map_sum, JA, hθ, hc, AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, jD_smulA]
  have hψN : ∀ x ∈ W.N T, ψ x ∈ Submodule.span (LetA O n') (Set.range c) :=
    fun x hx => (hmem _).2 ⟨x, hx, (hψ x).symm⟩
  obtain ⟨g', hg'⟩ := W'.resΓ_onto W'.gam
  obtain ⟨g, hg, hge⟩ := hG g'
  have Jγ : ∀ x y, E.jD T x = J y → E.jD T (W.γD T (W.resΓ g) x) = J (W'.γ T' y) := fun x y h => by
    rw [LocWach.γ, ← hg', ← hJ, E'.jD_act, TWact, map_id_comm _ _ _ (T.actT g) hge, hJ, ← h, E.jD_act, hg, TWact]
  have key := h10 (Submodule.span (LetA O n') (Set.range c)) ?_ (isBaseChange_span c hliA) ?_ ?_ ?_ ?_
  · rw [← key]
    ext z
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact (hmem y).1 hy
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨ψ x, hψN x hx, rfl⟩, hψ x⟩
  · refine ⟨r, c, fun j => Submodule.subset_span ⟨j, rfl⟩, fun x hx => ?_⟩
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hx
    refine ⟨a, ha.symm, fun a' ha' => funext ?_⟩
    exact Fintype.linearIndependent_iffₛ.1 hliA a' a (ha'.symm.trans ha.symm)
  · intro y hy
    obtain ⟨x, hx, h⟩ := (hmem y).1 hy
    exact (hmem _).2 ⟨_, W.N_Γ T _ x hx, Jγ x y h⟩
  · intro y hy
    obtain ⟨x, hx, h⟩ := (hmem y).1 hy
    obtain ⟨w, hw, h2⟩ := W.N_π T (W.resΓ g) x hx
    refine ⟨ψ w, hψN w hw, Jinj ?_⟩
    change J ((letπ : LetA O n') • ψ w) = _
    rw [JA, hψ, map_sub, ← h, ← Jγ x y h, ← map_sub, h2, jD_smulA, E.io_π, E'.io_π]
  · intro y hy
    obtain ⟨x, hx, h⟩ := (hmem y).1 hy
    obtain ⟨k, hk⟩ := W.N_φ T x hx
    refine ⟨k, (hmem _).2 ⟨W.Q ^ k • W.φD T x, hk, ?_⟩⟩
    rw [JA, jD_smulA, map_pow, map_pow E'.io, hQ, Jφ, E.jD_φ, h]
  · intro y hy
    obtain ⟨x, hx, h⟩ := (hmem y).1 hy
    obtain ⟨k, hk⟩ := W.N_φinv T x hx
    have h1 : ∀ z ∈ Submodule.span (LetA O n) (W.φD T '' (W.N T : Set (W.DD T))),
        ∃ w ∈ φspan W' T' (Submodule.span (LetA O n') (Set.range c)), J w = E.jD T z := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨u, hu, rfl⟩ := hz
        exact ⟨_, Submodule.subset_span ⟨ψ u, hψN u hu, rfl⟩, by rw [Jφ, hψ, E.jD_φ]⟩
      | zero => exact ⟨0, zero_mem _, by rw [map_zero, map_zero]⟩
      | add z z' _ _ h1 h2 =>
        obtain ⟨w, hw, e1⟩ := h1
        obtain ⟨w', hw', e2⟩ := h2
        exact ⟨w + w', add_mem hw hw', by rw [map_add, map_add, e1, e2]⟩
      | smul a z _ h1 =>
        obtain ⟨w, hw, e1⟩ := h1
        exact ⟨θ a • w, Submodule.smul_mem _ _ hw, by rw [JA, jD_smulA, hθ, e1]⟩
    obtain ⟨w, hw, e1⟩ := h1 (W.Q ^ k • x) hk
    refine ⟨k, (show w = W'.Q ^ k • y from Jinj ?_) ▸ hw⟩
    rw [e1, JA, jD_smulA, map_pow, map_pow E'.io, hQ, h]
end Generic
end GlobalTheory.NL.BaseField
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.WachTensor
noncomputable section
namespace GlobalTheory.NL.BaseField
section Two
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {K K' : FinExt l} {s : ℕ} {LL : FinExt l}
  {h : Good K s LL} {h' : Good K' s LL}
  {W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K))}
  {W' : LocWach (P.PD K') ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K'))}
  (E : EtSit P AI K s LL h W) (E' : EtSit P AI K' s LL h' W') (T : Lt K LL) (T' : Lt K' LL)
variable (hle : K.1 ≤ K'.1) (eT : ↥T'.L.T ≃ₗ[↥(OL LL)] ↥T.L.T)
  (hact : ∀ (g : ↥(GK K')) (t : ↥T'.L.T), eT (T'.actT g t) = T.actT ⟨(g : GQ l), GK_le hle g.2⟩ (eT t))
include hact
theorem modules_eq (h0 : K0 K' = K0 K) (a1 : ∀ x, ∃ x', E'.tie.io x' = E.tie.io x)
    (a2 : ∀ x, ∃ x', E.tie.io x' = E'.tie.io x) (e1 : ∀ x, ∃ x', E'.tie.ioE x' = E.tie.ioE x)
    (e2 : ∀ x, ∃ x', E.tie.ioE x' = E'.tie.ioE x) (hQ : E'.tie.io W'.Q = E.tie.io W.Q)
    (hinj : Function.Injective E'.tie.ioE)
    (hb : IsCrys (P.PD K) T.ρ → Nonempty (Module.Basis (Fin (Module.finrank ↥(OL LL) ↥T.L.T)) (AA K LL) ↥(W.N T)))
    (h10 : IsCrys (P.PD K') T'.ρ → p10 W' T') :
    (TensorProduct.map (LinearMap.id : RW LL →ₗ[↥(OL LL)] RW LL) eT.toLinearMap) '' Set.range (E'.tie.jD T') =
      Set.range (E.tie.jD T) ∧ (IsCrys (P.PD K) T.ρ → IsCrys (P.PD K') T'.ρ →
      (TensorProduct.map (LinearMap.id : RW LL →ₗ[↥(OL LL)] RW LL) eT.toLinearMap) ''
        (E'.tie.jD T' '' (W'.N T' : Set (W'.DD T'))) = E.tie.jD T '' (W.N T : Set (W.DD T))) := by
  have d1 := jD_mem_sit E' E T' T h0 e2 eT.toLinearMap (act_fwd T T' hle eT hact)
  have d2 := jD_bwd E E' T T' hle eT hact h0.symm e1
  refine ⟨Set.Subset.antisymm ?_ ?_, fun hT hT' => ?_⟩
  · rintro _ ⟨_, ⟨x', rfl⟩, rfl⟩
    exact d1 x'
  · rintro _ ⟨x, rfl⟩
    obtain ⟨x', hx'⟩ := d2 x
    exact ⟨_, ⟨x', rfl⟩, hx'⟩
  · exact (hb hT).elim fun b => N_eq E.tie E'.tie T T' eT hT (h10 hT') b hinj a1 a2 e1 hQ d2 d1
      fun g' => ⟨⟨(g' : GQ l), GK_le hle g'.2⟩, rfl, hact g'⟩
end Two
end GlobalTheory.NL.BaseField
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.WachTensor
noncomputable section
namespace GlobalTheory.NL.BaseField
set_option maxHeartbeats 1600000
theorem rings_mem (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime]
    (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL) (K' : FinExt l) (h' : Good K' s LL)
    (h0 : K0 K = K0 K') :
    (∀ a, ∃ a', ((F l).E K' s LL h').tie.io a' = ((F l).E K s LL h).tie.io a) ∧
      ∀ a, ∃ a', ((F l).E K' s LL h').tie.ioE a' = ((F l).E K s LL h).tie.ioE a := by
  obtain ⟨c1, -, c3, -, c5⟩ := GlobalTheory.HWL.TensorWitt.main l LL
  have h1 : ∀ a, ∃ a', ((F l).E K' s LL h').tie.io a' = ((F l).E K s LL h).tie.io a :=
    io_mem _ _ Subtype.val_injective (descends _) c3 (GlobalTheory.NL.IoXQ.main D HW F l K' s LL h').2.2.2.2.2.1
      (fun g' hg' => by
        obtain ⟨g, hg, e⟩ := ker_transfer _ _ h h0 g' hg'
        exact ⟨g, hg, congrArg ((D.locA l).gRW LL) e⟩)
      (sep_of_hausdorff _ (c5 _ (GlobalTheory.Cyc.εroot_sub_one_not_unit (D.locA l) s)).toIsHausdorff)
  refine ⟨h1, ioE_mem _ _ (((D.loc l).PD_p K').trans ((D.loc l).PD_p K).symm) h1 ?_⟩
  rw [(D.loc l).PD_p K]
  exact sep_of_hausdorff _ c1.toIsHausdorff
end GlobalTheory.NL.BaseField
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
namespace GlobalTheory.NL.WachMat
set_option maxHeartbeats 1600000
theorem X_pow_dvd_entry : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∀ (r a m m' : ℕ) (B G G₁ Pm P₁ P₁' : Matrix (Fin r) (Fin r) (AA K LL)), (∀ i j, (G - 1) i j ∈ Ideal.span {(letπ : AA K LL)}) → (∀ i j, (G₁ - 1) i j ∈ Ideal.span {(letπ : AA K LL)}) → (W.X ^ a) • (G * B.map (W.γA W.gam)) = (W.γA W.gam W.X ^ a) • (B * G₁) → P₁ * P₁' = (W.Q ^ m') • (1 : Matrix (Fin r) (Fin r) (AA K LL)) → Pm * B.map W.φA = (W.Q ^ m) • (B * P₁) → ∀ i j, W.X ^ a ∣ B i j := by
  intro D HW l hl K s LL h W r a m m' B G G₁ Pm P₁ P₁' hG hG₁ hγ hP hφ
  obtain ⟨Lγ, Lφ⟩ : LevLaws W := GlobalTheory.NL.Expansion.levLaws D HW l K s LL h
  have Lp := GlobalTheory.NL.lev_at_root_of_unity D HW l K s LL h
  obtain ⟨χ, hχ, -, -, -, -, hgam, -⟩ := GlobalTheory.NL.CycRing.rings_cyclotomic D HW l K s LL h
  obtain ⟨-, Wd, -⟩ := GlobalTheory.NL.WDiv.weierstrass_dense D HW l K s LL h
  have hp : ((D.loc l).PD K).p = l := (D.loc l).PD_p K
  rw [hp] at Lγ Lφ
  have hroot : ∀ (j : ℕ) (ζ : ↥LL.1), ζ ^ (l ^ j) = 1 → ∃ j : ℕ, IsPrimitiveRoot ζ (l ^ j) := by
    intro j ζ h1
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hl.out).1 (orderOf_dvd_of_pow_eq_one h1)
    exact ⟨k, hk ▸ IsPrimitiveRoot.orderOf ζ⟩
  set u : ↥LL.1 := algebraMap ↥(OL LL) ↥LL.1 (W.χΓ W.gam : ↥(OL LL)) with hudef
  have hu0 : u ≠ 0 := ((W.χΓ W.gam).isUnit.map (algebraMap ↥(OL LL) ↥LL.1)).ne_zero
  have hu : ∀ n : ℕ, n ≠ 0 → u ^ n ≠ 1 := by
    intro n hn h1
    have h2 := GlobalTheory.Cyc.norm_unit_zpow_sub_one l s (χ W.gam) h.1 h.2.1 hgam n (by exact_mod_cast hn)
    have h3 : ((χ W.gam : ℤ_[l]ˣ) : ℤ_[l]) ^ n = 1 := by
      have inj : Function.Injective (algebraMap ℤ_[l] ↥LL.1) := by
        rw [IsScalarTower.algebraMap_eq ℤ_[l] ℚ_[l] ↥LL.1]
        exact (algebraMap ℚ_[l] ↥LL.1).injective.comp Subtype.val_injective
      apply inj
      rw [map_pow, map_one, IsScalarTower.algebraMap_apply ℤ_[l] ↥(OL LL) ↥LL.1, hχ]
      exact h1
    rw [zpow_natCast, Units.val_pow_eq_pow_val, h3, sub_self, norm_zero] at h2
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl.out.pos
    refine mul_ne_zero (zpow_pos hl0 _).ne' (norm_ne_zero_iff.2 ?_) h2.symm
    exact_mod_cast hn
  have base : ∀ (i : Let K) p q, PowerSeries.X ^ a ∣ W.lev i 1 (B p q) := by
    intro i
    have r1 : IsPrimitiveRoot (1 : ↥LL.1) (l ^ 0) := by
      rw [pow_zero]; exact IsPrimitiveRoot.one
    obtain ⟨⟨x, -, hx, w₀, -, hπ⟩, -, hX, -⟩ := Lp i 1 ⟨0, r1⟩
    obtain ⟨⟨w, hw, hX⟩, -⟩ := hX (one_pow _)
    rw [hx, sub_self, map_zero, zero_add] at hπ
    have hγ1 : ∀ f, W.lev i 1 (W.γA W.gam f) = PowerSeries.rescale u (W.lev i 1 f) := by
      refine Lγ W.gam i 1 1 0 1 r1 ?_ (one_pow _).symm
      rw [Nat.cast_one, W.gam_gen]
      exact_mod_cast Nat.zero_le _
    have hone : ∀ G : Matrix (Fin r) (Fin r) (AA K LL), (∀ p q, (G - 1) p q ∈ Ideal.span {(letπ : AA K LL)}) →
        ∀ p q, PowerSeries.X ∣ (G.map (W.lev i 1) - 1) p q := by
      intro G hG p q
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (hG p q)
      have e : (G.map (W.lev i 1) - 1) p q = W.lev i 1 ((G - 1) p q) := by
        rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      rw [e, hc, map_mul, hπ, mul_assoc]
      exact dvd_mul_right _ _
    refine X_pow_dvd_of_rescale u hu0 hu w hw a (B.map (W.lev i 1)) (G.map (W.lev i 1)) (G₁.map (W.lev i 1))
      (hone G hG) (hone G₁ hG₁) ?_
    ext1 p q
    have h1 := congrArg (W.lev i 1) (congrFun (congrFun hγ p) q)
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.map_apply, map_mul, map_pow, map_sum,
      hγ1] at h1
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.map_apply, ← hX]
    exact h1
  have hB := pow_smul_eq W.Q m m' B (B.map W.φA) Pm P₁ P₁' hP hφ
  have step : ∀ j : ℕ, j ≤ s - 1 → ∀ (i : Let K) (ζ : ↥LL.1), ζ ^ (l ^ j) = 1 → ∀ p q,
      PowerSeries.X ^ a ∣ W.lev i ζ (B p q) := by
    intro j
    induction j with
    | zero =>
      intro _ i ζ hζ
      rw [pow_zero, pow_one] at hζ
      subst hζ
      exact base i
    | succ j ih =>
      intro hj i ζ hζ
      have hr := hroot _ ζ hζ
      have hζ' : ζ ^ (l ^ (s - 1)) = 1 := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
        rw [hd, pow_add, pow_mul, hζ, one_pow]
      obtain ⟨-, -, hX, -⟩ := Lp i ζ hr
      obtain ⟨-, hQ⟩ := hX hζ'
      refine dvd_map_of_pow_smul_eq (W.lev i ζ : AA K LL →+* PowerSeries ↥LL.1) W.Q hQ _ B _ Pm P₁' hB _ fun p q => ?_
      change _ ∣ W.lev i ζ (W.φA (B p q))
      rw [Lφ i ζ hr]
      refine X_pow_dvd_rescale _ _ _ (ih (by omega) _ _ ?_ p q)
      rw [← pow_mul, ← pow_succ', hζ]
  intro p q
  refine Wd a (B p q) fun i ζ hζ => ?_
  exact Ideal.mem_comap.2 (Ideal.mem_span_singleton.2 (step _ le_rfl i ζ hζ p q))
end GlobalTheory.NL.WachMat
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
namespace GlobalTheory.NL.FrobeniusMatrixUniqueness
set_option maxHeartbeats 800000
theorem main : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), WachCharacterisation D HW F := by
  intro D HW F l _ K s LL h T hT N₁ hfree hbc hγN₁ hγπ hφ hφinv
  obtain ⟨a, h1, h2⟩ := GlobalTheory.T.wachFreeLattice_eq_wachLattice_invert_X D HW F l K s LL h T hT N₁ hfree hbc hφ hφinv
  obtain ⟨nb⟩ := GlobalTheory.NL.N_basis D HW F l K s LL h T hT
  obtain ⟨r₁, ⟨b₁⟩⟩ := basis_of_freeA _ T hfree
  haveI : Nontrivial ((HW l).W K s LL h).EE := ((HW l).W K s LL h).EE_inj.nontrivial
  have hr : r₁ = Module.finrank ↥(OL LL) ↥T.L.T := by
    have e := (hbc.basis b₁).indexEquiv ((((HW l).W K s LL h).N_base T hT).basis nb)
    simpa using Fintype.card_congr e
  subst hr
  have hmat := fun r a m m' B G G₁ Pm P₁ P₁' =>
    GlobalTheory.NL.WachMat.X_pow_dvd_entry D HW l K s LL h r a m m' B G G₁ Pm P₁ P₁'
  have hγ₁ : ∀ x ∈ N₁, ∃ y ∈ N₁, ((HW l).W K s LL h).γ T x - x = (letπ : AA K LL) • y := by
    intro x hx
    obtain ⟨y, hy, e⟩ := hγπ x hx
    exact ⟨y, hy, e.symm⟩
  have hγN : ∀ x ∈ ((HW l).W K s LL h).N T, ∃ y ∈ ((HW l).W K s LL h).N T,
      ((HW l).W K s LL h).γ T x - x = (letπ : AA K LL) • y :=
    fun x hx => ((HW l).W K s LL h).N_π T _ x hx
  apply le_antisymm
  · exact le_of_X_pow_smul_le _ T hmat nb b₁ hγN (((HW l).W K s LL h).N_φ T) hγ₁ hφ hφinv a h1
  · exact le_of_X_pow_smul_le _ T hmat b₁ nb hγ₁ hφ hγN (((HW l).W K s LL h).N_φ T)
      (((HW l).W K s LL h).N_φinv T) a h2
end GlobalTheory.NL.FrobeniusMatrixUniqueness
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.WachTensor
noncomputable section
namespace GlobalTheory.NL.BaseField
set_option maxHeartbeats 800000
theorem base_indep : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; ∀ (K' : FinExt l) (h' : Good K' s LL) (hle : K.1 ≤ K'.1), K0 K' = K0 K → let W' := (HW l).W K' s LL h'; let E' := ((F l).E K' s LL h').tie; Set.range E.io = Set.range E'.io ∧ Set.range E.ioE = Set.range E'.ioE ∧ ∀ (T : Lt K LL) (T' : Lt K' LL) (eT : ↥T'.L.T ≃ₗ[↥(OL LL)] ↥T.L.T), (∀ (g : ↥(GK K')) (t : ↥T'.L.T), eT (T'.actT g t) = T.actT ⟨(g : GQ l), GK_le hle g.2⟩ (eT t)) → (TensorProduct.map (LinearMap.id : RW LL →ₗ[↥(OL LL)] RW LL) eT.toLinearMap) '' Set.range (E'.jD T') = Set.range (E.jD T) ∧ (IsCrys ((D.loc l).PD K) T.ρ → IsCrys ((D.loc l).PD K') T'.ρ → (TensorProduct.map (LinearMap.id : RW LL →ₗ[↥(OL LL)] RW LL) eT.toLinearMap) '' (E'.jD T' '' (W'.N T' : Set (W'.DD T'))) = E.jD T '' (W.N T : Set (W.DD T))) := by
  intro D HW F l _ K s LL h W E K' h' hle h0 W' E'
  have a1 := (rings_mem D HW F l K s LL h K' h' h0.symm).1
  have e1 := (rings_mem D HW F l K s LL h K' h' h0.symm).2
  have a2 := (rings_mem D HW F l K' s LL h' K h h0).1
  have e2 := (rings_mem D HW F l K' s LL h' K h h0).2
  have q := (GlobalTheory.NL.IoXQ.main D HW F l K s LL h).2.1
  have q1 := (GlobalTheory.NL.IoXQ.main D HW F l K' s LL h').2.1
  have q2 := (GlobalTheory.NL.IoXQ.main D HW F l K' s LL h').2.2.2.1
  refine ⟨?_, ?_, fun T T' eT hact => ?_⟩
  · exact Set.Subset.antisymm (Set.range_subset_iff.2 a1) (Set.range_subset_iff.2 a2)
  · exact Set.Subset.antisymm (Set.range_subset_iff.2 e1) (Set.range_subset_iff.2 e2)
  have hb := N_basis D HW F l K s LL h T
  have h10 : IsCrys ((D.loc l).PD K') T'.ρ → p10 ((HW l).W K' s LL h') T' := GlobalTheory.NL.FrobeniusMatrixUniqueness.main D HW F l K' s LL h' T'
  exact modules_eq ((F l).E K s LL h) ((F l).E K' s LL h') T T' hle eT hact h0 a1 a2 e1 e2 (q1.trans q.symm)
    q2 hb h10
end GlobalTheory.NL.BaseField
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
namespace GlobalTheory.NL.CrystallineBase
variable {l : ℕ} [Fact l.Prime]
theorem restrict_crys (D : Formalism.BasicNotions.D7) {K K' LL : FinExt l} (hle : K.1 ≤ K'.1) (T : Lt K LL)
    (hT : IsCrys ((D.loc l).PD K) T.ρ) : IsCrys ((D.loc l).PD K') (resLt (K := K) (K' := K') (LL := LL) hle T).ρ :=
  (GlobalTheory.Per.TiedRestrict.restrict_crys_deRham l (D.loc l) (D.locA l) (D.locT l) K K' LL hle T.V T.ρ).1 hT
end GlobalTheory.NL.CrystallineBase
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.NL.CrystallineBase
noncomputable section
namespace GlobalTheory.NL.XNTransfer
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
    {W : LocWach PD LL O v n}
theorem exists_aN_iff (E : EtTie W RA RW inclR φR gR πA) (T : LocLat G Qp LL O) (a : LetA O n)
    (r : RA) (hr : E.io a = r) (w : TW RW T) :
    (∃ z ∈ aN W T a, E.jD T z = w) ↔ ∃ y ∈ E.jD T '' (W.N T : Set (W.DD T)), w = inclR r • y := by
  have hs : ∀ x : W.DD T, E.jD T (a • x) = inclR r • E.jD T x := fun x => by
    rw [← algebraMap_smul W.EE a x, E.jD_smul, E.ioE_ext, hr]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, hs x⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨a • x, ⟨x, hx, rfl⟩, hs x⟩
end Generic
end GlobalTheory.NL.XNTransfer
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.NL.CrystallineBase
noncomputable section
namespace GlobalTheory.NL.XNTransfer
theorem image_map_refl {O R M : Type} [CommRing O] [AddCommGroup R] [Module O R] [AddCommGroup M]
    [Module O M] (S : Set (R ⊗[O] M)) :
    (TensorProduct.map (LinearMap.id : R →ₗ[O] R) (LinearEquiv.refl O M).toLinearMap) '' S = S := by
  have : TensorProduct.map (LinearMap.id : R →ₗ[O] R) (LinearEquiv.refl O M).toLinearMap = LinearMap.id :=
    TensorProduct.map_id
  rw [this]
  exact Set.image_id S
end GlobalTheory.NL.XNTransfer
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.NL.CrystallineBase
noncomputable section
namespace GlobalTheory.NL.XNTransfer
set_option synthInstance.maxHeartbeats 200000
theorem main : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL) (K' : FinExt l) (h' : Good K' s LL) (hle : K.1 ≤ K'.1), K0 K' = K0 K → ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (z' : ((HW l).W K' s LL h').DD (resLt (K := K) (K' := K') (LL := LL) hle T)), z' ∈ aN ((HW l).W K' s LL h') (resLt (K := K) (K' := K') (LL := LL) hle T) ((HW l).W K' s LL h').X → ∃ z ∈ aN ((HW l).W K s LL h) T ((HW l).W K s LL h).X, ((F l).E K s LL h).tie.jD T z = toTW hle T (((F l).E K' s LL h').tie.jD (resLt (K := K) (K' := K') (LL := LL) hle T) z') := by
  intro D HW F l _ K s LL h K' h' hle hK0 T hT z' hz'
  have hN := ((GlobalTheory.NL.BaseField.base_indep D HW F l K s LL h K' h' hle hK0).2.2 T
    (resLt (K := K) (K' := K') (LL := LL) hle T) (LinearEquiv.refl ↥(OL LL) ↥T.L.T) (fun _ _ => rfl)).2 hT
    (restrict_crys D hle T hT)
  have hN2 := (image_map_refl (O := ↥(OL LL)) (R := RW LL) (M := ↥T.L.T) _).symm.trans hN
  have h1 := (exists_aN_iff ((F l).E K' s LL h').tie (resLt (K := K) (K' := K') (LL := LL) hle T) _ _
    (GlobalTheory.NL.IoXQ.main D HW F l K' s LL h').1 _).1 ⟨z', hz', rfl⟩
  refine (exists_aN_iff ((F l).E K s LL h).tie T _ _ (GlobalTheory.NL.IoXQ.main D HW F l K s LL h).1 _).2 ?_
  refine h1.elim fun y hy => ⟨toTW hle T y, ?_, hy.2⟩
  exact hN2.subset hy.1
end GlobalTheory.NL.XNTransfer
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.NL.CrystallineBase
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL) (K' : FinExt l) (h' : Good K' s LL) (hle : K.1 ≤ K'.1), K0 K' = K0 K → ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (z' : ((HW l).W K' s LL h').DD (resLt (K := K) (K' := K') (LL := LL) hle T)), z' ∈ aN ((HW l).W K' s LL h') (resLt (K := K) (K' := K') (LL := LL) hle T) ((HW l).W K' s LL h').X → ∃ z ∈ aN ((HW l).W K s LL h) T ((HW l).W K s LL h).X, ((F l).E K s LL h).tie.jD T z = toTW hle T (((F l).E K' s LL h').tie.jD (resLt (K := K) (K' := K') (LL := LL) hle T) z') := by
  first | exact @GlobalTheory.NL.XNTransfer.main | exact GlobalTheory.NL.XNTransfer.main | (intros; apply GlobalTheory.NL.XNTransfer.main <;> assumption)
