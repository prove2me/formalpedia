-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.gqD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:40:15.420168+00:00
-- url     : https://prove2.me/submissions/c9340a0c-fa7b-4fc8-86b4-63cb21d2a0ff

import Definitions.hex_1a.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_SmulMkIff
import Definitions.hex_37.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_MemCenterSupExistsScalarMul
import Definitions.hex_97.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_IotaEx
import Definitions.hex_e1.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_MassFin
import Definitions.hex_c3.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_EmbAlg
import Definitions.hex_99.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_StabLe
import Definitions.hex_93.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceFibreCardinality_OrbOne
import Definitions.hex_c7.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_FinD
import Definitions.hex_93.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_OneD
import Definitions.hex_b1.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_FinMulSupp
import Theorems.hex_bf.hex_1f.Thm_UpperTheory_V_Z_Sym_Glob_cm_ne
import Theorems.hex_06.hex_2a.Thm_UpperTheory_V_Z_Sym_Glob_Dat_Ok_ne0
import Theorems.hex_f6.hex_f4.Thm_UpperTheory_V_Z_Sym_Glob_cv_reg
import Theorems.hex_ec.hex_52.Thm_UpperTheory_V_Z_Sym_Glob_ae_mem
import Theorems.hex_9a.hex_8d.Thm_UpperTheory_V_Z_Sym_Glob_ae_reg
import Theorems.hex_49.hex_02.Thm_UpperTheory_V_Z_Sym_Glob_prod_split
import Theorems.hex_f6.hex_bf.Thm_UpperTheory_V_Z_Sym_Glob_zEx
import Theorems.hex_22.hex_a3.Thm_UpperTheory_V_Z_Sym_Glob_conj_sup
import Theorems.hex_66.hex_c3.Thm_UpperTheory_V_Z_Sym_Glob_cu_map
import Theorems.hex_07.hex_87.Thm_UpperTheory_V_Z_Sym_Glob_dx_ext
import Theorems.hex_13.hex_37.Thm_UpperTheory_V_Z_Sym_Glob_embAlg
import Theorems.hex_c8.hex_c0.Thm_UpperTheory_V_Z_Sym_Glob_emb_map
import Theorems.hex_bf.hex_59.Thm_UpperTheory_V_Z_Sym_Glob_gqAbs
import Theorems.hex_c7.hex_02.Thm_UpperTheory_V_Z_Sym_Glob_hasTr_map
import Theorems.hex_d6.hex_f3.Thm_UpperTheory_V_Z_Sym_Glob_iotaEx
import Theorems.hex_d2.hex_4c.Thm_UpperTheory_V_Z_Sym_Glob_isIntegral_Ov
import Theorems.hex_95.hex_01.Thm_UpperTheory_V_Z_Sym_Glob_massFin
import Theorems.hex_b4.hex_88.Thm_UpperTheory_V_Z_Sym_Glob_scal_comm
import Theorems.hex_c0.hex_d2.Thm_UpperTheory_V_Z_Sym_Glob_smul_mk_iff
import Theorems.hex_0e.hex_62.Thm_UpperTheory_V_Z_Sym_Glob_stabLe
import Theorems.hex_e8.hex_4d.Thm_UpperTheory_V_Z_Sym_Loc_finD
import Theorems.hex_29.hex_9f.Thm_UpperTheory_V_Z_Sym_Loc_oneD
import Theorems.hex_0e.hex_b1.Thm_UpperTheory_V_Z_Sym_Tf_orbOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UpperTheory.V.Z.Sym.Loc
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
variable {F : Type} [Field F] [NumberField F] {Δ : F}
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution (D : Dat Δ) (hD : D.Ok) (ι : DX Δ →* DA Δ) (hι : IsIotaD ι) (t : Dat.Par F) (ht : D.Cone t) (τ : F) (hτ : IsCM τ)
    (hA : D.admitted t τ) (γ : DX Δ) (j : (Etau F τ)ˣ →* DX Δ) (hγ : HasTr γ τ) (hj : IsEmb τ γ j) (δ : DX Δ)
    (fv : ∀ v : Pl F, DX (cv v Δ) → ℂ) (hinv : ∀ v, ∀ u ∈ D.J2v v, ∀ x, fv v (u⁻¹ * x * u) = fv v x) (a b : Pl F → ℂ)
    (hloc : ∀ v jv, IsEmb (cv v τ) ((ι γ).1 v) jv → (∀ s, jv s * (ι δ).1 v = (ι δ).1 v * jv s) ∧
      FinOrb jv (MonoidHom.id _) (ZD _ ⊔ D.J2v v) (fv v) ((ι δ).1 v) ∧
      (v ∈ D.Sg → orb jv (Cint (Ov v) _) (MonoidHom.id _) (ZD _ ⊔ D.J2v v) (fv v) ((ι δ).1 v) = a v) ∧
      (v ∉ D.Sg → orb jv (Cint (Ov v) _) (MonoidHom.id _) (ZD _ ⊔ D.J2v v) (fv v) ((ι δ).1 v) = b v ∧
        ((ι γ).1 v ∈ KD _ (Ov v) → (∃ u : (Ov v)ˣ, algebraMap (Ov v) (Kv v) u = cv v τ ^ 2 - 4) → fv v ((ι δ).1 v) = 1 ∧
          ∀ y, fv v (y⁻¹ * (ι δ).1 v * y) ≠ 0 → ∃ s, ∃ u ∈ ZD _ ⊔ KD _ (Ov v), y = jv s * u))) :
    gqOn (ι.comp j) (scalE τ) D.UZ (fun y => ∏ᶠ v, fv v ((y.out⁻¹ * ι δ * y.out).1 v)) =
      (∏ v ∈ D.Sg, a v) * (ms τ * ∏ᶠ (v) (_ : v ∉ D.Sg), b v) := by
  classical
  haveI := hD.real
  have hτ4 : τ ^ 2 - 4 ≠ 0 := cm_ne hτ
  have hΔ : Δ ≠ 0 := hD.ne0
  have hex : ∃ φ : (Etau F τ)ˣ →* TA τ, IsDiagT τ φ := (iotaEx F Δ).2.2 τ
  have hφ : IsDiagT τ hex.choose := hex.choose_spec
  have hchar : ∀ v : Pl F, CharZero (Kv v) := fun v =>
    charZero_of_injective_algebraMap (algebraMap F (Kv v)).injective
  have hΔv : ∀ v : Pl F, cv v Δ ≠ 0 := fun v => (map_ne_zero (cv v)).2 hΔ
  have hτv : ∀ v : Pl F, cv v τ ^ 2 - 4 ≠ 0 := fun v => cv_reg hτ4 v
  have hγv : ∀ v : Pl F, HasTr ((ι γ).1 v) (cv v τ) := fun v => hasTr_map (cv v) (hι γ v) hγ
  have hjex : ∀ v : Pl F, ∃ jv : (Etau (Kv v) (cv v τ))ˣ →* DX (cv v Δ), IsEmb (cv v τ) ((ι γ).1 v) jv := by
    intro v
    haveI := hchar v
    exact (embAlg (Kv v) (cv v Δ) (cv v τ) (hΔv v) (hτv v) _ (hγv v)).1
  choose jv hjv using hjex
  have hιγ : ∀ᶠ v : Pl F in Filter.cofinite, (ι γ).1 v ∈ KD (cv v Δ) (Ov v) := (ι γ).2
  have hgood : ∀ᶠ v : Pl F in Filter.cofinite,
      (ι γ).1 v ∈ KD (cv v Δ) (Ov v) ∧ (∃ u : (Ov v)ˣ, algebraMap (Ov v) (Kv v) u = cv v τ ^ 2 - 4) ∧
        cv v τ ∈ v.adicCompletionIntegers F :=
    (hιγ.and (ae_reg hτ4)).and (ae_mem τ) |>.mono fun v h => ⟨h.1.1, h.1.2, h.2⟩
  have hSbfin := Filter.eventually_cofinite.1 hgood
  have hSg : D.Sg ⊆ D.Sg ∪ hSbfin.toFinset := Finset.subset_union_left
  have hnotS : ∀ v ∉ D.Sg ∪ hSbfin.toFinset, v ∉ D.Sg ∧ ((ι γ).1 v ∈ KD (cv v Δ) (Ov v) ∧
      (∃ u : (Ov v)ˣ, algebraMap (Ov v) (Kv v) u = cv v τ ^ 2 - 4) ∧ cv v τ ∈ v.adicCompletionIntegers F) := by
    intro v hv
    simp only [Finset.mem_union, not_or, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hv
    exact hv
  have hJ : ∀ v ∉ D.Sg, D.J2v v = KD (cv v Δ) (Ov v) := fun v hv => by simp [Dat.J2v, hv]
  have hcomm : ∀ v (s : (Etau (Kv v) (cv v τ))ˣ), (jv v s)⁻¹ * (ι δ).1 v * jv v s = (ι δ).1 v := by
    intro v s
    have hc := (hloc v (jv v) (hjv v)).1 s
    rw [mul_assoc, ← hc, ← mul_assoc, inv_mul_cancel, one_mul]
  have hoff : ∀ v ∉ D.Sg ∪ hSbfin.toFinset, Subgroup.comap (jv v) (ZD (cv v Δ) ⊔ KD (cv v Δ) (Ov v)) =
      Cint (Ov v) (cv v τ) ∧ Subgroup.map (jv v) (Cu (Ov v) (cv v τ)) ≤ KD (cv v Δ) (Ov v) := by
    intro v hv
    obtain ⟨hvSg, hKD, hunit, hint⟩ := hnotS v hv
    have hL := hD.off v hvSg
    exact ⟨(oneD (Ov v) (Kv v) (cv v Δ) (cv v τ) hL (hτv v) _ (jv v) (hγv v) (hjv v) hKD hunit).1,
      cu_map (Ov v) (isIntegral_Ov.2 hint) hunit hL.two (hjv v) hKD⟩
  refine (gqAbs (fun v => ZD (cv v Δ) ⊔ D.J2v v) (fun v => Cint (Ov v) (cv v τ))
    (rpg (fun v : Pl F => DX (cv v Δ)) fun v => KD (cv v Δ) (Ov v))
    (rpg (fun v : Pl F => (Etau (Kv v) (cv v τ))ˣ) fun v => Cu (Ov v) (cv v τ))
    jv (MonoidHom.id _) (fun v => MonoidHom.id _) (fun g => ∏ᶠ v, fv v (g.1 v)) fv (ι δ) hex.choose (ι.comp j)
    (scalE τ) ?_ (fun v g => rfl) (fun g => rfl) ?_ ?_ (D.Sg ∪ hSbfin.toFinset) ?_ ?_ ?_ ?_ ?_
    (massFin F τ hτ hex.choose hφ).1 (massFin F τ hτ hex.choose hφ).2).trans ?_
  · intro h v
    apply dx_ext
    show mt ((ι (j h)).1 v) = mt (jv v ((hex.choose h).1 v))
    rw [hι (j h) v]
    exact (emb_map (cv v) (hι γ v) hj (hjv v) h ((hex.choose h).1 v) (hφ h v)).symm
  · intro v u hu x
    exact conj_sup (hinv v) u hu x
  · intro v s
    exact hcomm v s
  · intro v _
    exact (hloc v (jv v) (hjv v)).2.1
  · intro v hv
    obtain ⟨hvSg, hKD, hunit, hint⟩ := hnotS v hv
    have hl := ((hloc v (jv v) (hjv v)).2.2.2 hvSg).2 hKD hunit
    obtain ⟨h1, h2⟩ := hoff v hv
    rw [hJ v hvSg]
    refine ⟨le_sup_right, ?_, ?_, hl.1, hl.2⟩
    · rw [← h1]
      exact Subgroup.map_le_iff_le_comap.1 (h2.trans le_sup_right)
    · rw [← h1]
      exact Subgroup.map_comap_le _ _
  · intro v hv
    exact (hoff v hv).2
  · intro v
    by_cases hvSg : v ∈ D.Sg
    · have hJS : D.J2v v = (D.S v).J2 := by simp [Dat.J2v, hvSg]
      obtain ⟨z, hz⟩ := zEx (hτv v)
      have hdo := SigOk.D_orb (hD.sig v hvSg) (t v) (ht v hvSg) (cv v τ) _ (jv v) (hτv v) (hγv v) (hjv v) z hz
      haveI := hchar v
      have hsl := (stabLe (Ov v) (Kv v) (cv v Δ) (cv v τ) (hΔv v) (hτv v)).1 _ (jv v) (hγv v) (hjv v)
      show ∀ y : DX (cv v Δ) ⧸ (ZD (cv v Δ) ⊔ D.J2v v), _
      rw [hJS]
      intro y
      refine ⟨?_, hdo.2.2.2.2 (hA v hvSg) y⟩
      intro s hs
      rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff] at hs
      have hs' : jv v s • ((y.out : DX (cv v Δ)) : DX (cv v Δ) ⧸ (ZD (cv v Δ) ⊔ (D.S v).J2)) = y.out := by
        rw [QuotientGroup.out_eq']
        exact hs
      rw [smul_mk_iff] at hs'
      exact hsl y.out s (sup_le_sup_left (SigOk.levelTwoLeIntegral (hD.sig v hvSg)) _ hs')
    · show ∀ y : DX (cv v Δ) ⧸ (ZD (cv v Δ) ⊔ D.J2v v), _
      rw [hJ v hvSg]
      intro y
      exact (finD (Ov v) (Kv v) (cv v Δ) (cv v τ) (hD.off v hvSg) (hτv v) _ (jv v) (hγv v) (hjv v)).2.2 y
  · intro z hz v y
    obtain ⟨c, hc⟩ := hz
    have hsc : IsScal (Units.map (cv v : F →* Kv v) c) ((ι (j z)).1 v) := by
      unfold IsScal
      rw [hι, hj, ← hc]
      simp only [Units.coe_map, MonoidHom.coe_coe, QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im,
        zero_smul, add_zero]
      ext i k : 1
      by_cases hik : i = k
      · subst hik
        ext <;> simp [lmap, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      · ext <;> simp [lmap, hik]
    have hZ : (ι (j z)).1 v ∈ ZD (cv v Δ) := by
      rw [ZD, Subgroup.mem_subgroupOf]
      refine ⟨Units.map (cv v : F →* Kv v) c, ?_⟩
      ext : 1
      simp
      exact hsc.symm
    show y⁻¹ * (ι (j z)).1 v * y ∈ ZD (cv v Δ) ⊔ D.J2v v
    rw [mul_assoc, scal_comm hsc y, ← mul_assoc, inv_mul_cancel, one_mul]
    exact Subgroup.mem_sup_left hZ
  · have hms : ms τ = mass hex.choose (scalE τ)
        ((rpg (fun v : Pl F => (Etau (Kv v) (cv v τ))ˣ) fun v => Cu (Ov v) (cv v τ)).box
          fun v => Cint (Ov v) (cv v τ)) := by
      rw [ms, dif_pos hex]
    have hb1 : ∀ v ∉ D.Sg ∪ hSbfin.toFinset, b v = 1 := by
      intro v hv
      obtain ⟨hvSg, hKD, hunit, hint⟩ := hnotS v hv
      have hl := (hloc v (jv v) (hjv v)).2.2.2 hvSg
      have hl2 := hl.2 hKD hunit
      have hmap : Subgroup.map (jv v) (Cint (Ov v) (cv v τ)) ≤ ZD (cv v Δ) ⊔ D.J2v v := by
        rw [hJ v hvSg, ← (hoff v hv).1]
        exact Subgroup.map_comap_le _ _
      have horb : ∀ y : DX (cv v Δ), fv v (y⁻¹ * (ι δ).1 v * (MonoidHom.id _) y) ≠ 0 →
          ∃ s, ∃ u ∈ ZD (cv v Δ) ⊔ D.J2v v, y = jv v s * u := by
        rw [hJ v hvSg]
        exact hl2.2
      rw [← hl.1]
      exact (UpperTheory.V.Z.Sym.Tf.orbOne _ _ (jv v) (Cint (Ov v) (cv v τ)) (MonoidHom.id _) (ZD (cv v Δ) ⊔ D.J2v v) (fv v) ((ι δ).1 v)
        (conj_sup (hinv v)) (hcomm v) hmap horb).trans hl2.1
    have e := prod_split D.Sg (D.Sg ∪ hSbfin.toFinset) hSg a b
      (fun v => orb (jv v) (Cint (Ov v) (cv v τ)) (MonoidHom.id _) (ZD (cv v Δ) ⊔ D.J2v v) (fv v) ((ι δ).1 v))
      (fun v hv => (hloc v (jv v) (hjv v)).2.2.1 hv) (fun v hv => ((hloc v (jv v) (hjv v)).2.2.2 hv).1) hb1
    rw [hms]
    change _ * ∏ v ∈ D.Sg ∪ hSbfin.toFinset, orb (jv v) (Cint (Ov v) (cv v τ)) (MonoidHom.id _)
      (ZD (cv v Δ) ⊔ D.J2v v) (fv v) ((ι δ).1 v) = _
    rw [e]
    ring
end UpperTheory.V.Z.Sym.Glob
