-- Prove2me | solution 1 for GlobalTheory.T.diamondElement_integral_support_lastRow
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:34:16.241638+00:00
-- url     : https://prove2.me/submissions/b9dc7662-872c-4a3f-94b7-338e6924f38e

import Mathlib
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondElementIntegralSupportLastRow
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_06.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceProjectionZeroIntegralIffComponentsAboveStatement
import Definitions.hex_98.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondElementIntegralSupportLastRowStatement
import Theorems.hex_ec.hex_b7.Thm_Formalism_UG_P_afsplit_prV_IE
import Theorems.hex_8f.hex_81.Thm_GlobalTheory_Mem_Col2_PtExist_int_of_uni
import Theorems.hex_32.hex_23.Thm_GlobalTheory_Mem_Dil_adAt_of_bc_eq_one
import Theorems.hex_a2.hex_43.Thm_GlobalTheory_Mem_Dil_ee_mem
import Theorems.hex_c7.hex_6a.Thm_GlobalTheory_Mem_Dil_ee_ne
import Theorems.hex_24.hex_95.Thm_GlobalTheory_Mem_Dil_ee_self
import Theorems.hex_76.hex_09.Thm_GlobalTheory_Mem_Dil_exists_res
import Theorems.hex_b7.hex_00.Thm_GlobalTheory_Mem_Dil_fT_kill
import Theorems.hex_45.hex_95.Thm_GlobalTheory_Mem_Dil_mem_of_smul_eq_zero
import Theorems.hex_f4.hex_7c.Thm_GlobalTheory_Mem_Dil_mulVec_ee
import Theorems.hex_68.hex_36.Thm_GlobalTheory_Mem_Dil_psi_inclE
import Theorems.hex_a8.hex_90.Thm_GlobalTheory_Mem_Dil_psi_prV
import Theorems.hex_c0.hex_f1.Thm_GlobalTheory_Mem_Dil_val_coord_le
import Theorems.hex_80.hex_42.Thm_GlobalTheory_Mem_Dil_val_entry_le
import Theorems.hex_5d.hex_a6.Thm_GlobalTheory_Mem_Dil_val_lt_one
import Theorems.hex_63.hex_3f.Thm_P2M_GlobalTheory_Mem_Dil_conjP_conjP__060ed04e70a0
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.Mem.Dil
section Main
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
  {hc : Formalism.BasicNotions.CMData F E} {n T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {S : Formalism.L2.Forms.StepLevel F E hc.sig (1 : Matrix (Fin n) (Fin n) E) T f bad}
  {π : 𝓞 E} {P : HeightOneSpectrum (𝓞 E)} {v : HeightOneSpectrum (𝓞 F)}
local notation "ι" => Formalism.UG.inclE (F := F) (v.adicCompletion F)
set_option maxHeartbeats 2000000
theorem last_row (hLb : IsBase S π) (hv : (T : 𝓞 F) ∈ v.asIdeal) (hP : P.under (𝓞 F) = v)
    (hw : ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) = v → w = P ∨ w = conjPrime₂ P)
    (h2 : π ∉ P.asIdeal ^ 2) (h3 : π ∉ (conjPrime₂ P).asIdeal)
    (hk : ∀ t t' : latS (F := F) (v.adicCompletion F) (intV E v)
      (Submodule.span (𝓞 E) (dualSet (hc.sig : E →+* E) 1 S.Lb)),
      t'.1 = Formalism.UG.inclE (F := F) (v.adicCompletion F) (π : E) • t.1 → S.fT v hv t' = 0)
    {g g' : GL (Fin n) (E ⊗[F] v.adicCompletion F)}
    (hg : g ∈ stabGL (latS (F := F) (v.adicCompletion F) (intV E v)
      (Submodule.span (𝓞 E) (dualSet (hc.sig : E →+* E) 1 S.Lb))))
    (hg' : g' ∈ stabGL (latS (F := F) (v.adicCompletion F) (intV E v)
      (Submodule.span (𝓞 E) (dualSet (hc.sig : E →+* E) 1 S.Lb))))
    (hgg : g * g' = 1) {a : ℤ}
    (hfun : ∀ x : latS (F := F) (v.adicCompletion F) (intV E v)
      (Submodule.span (𝓞 E) (dualSet (hc.sig : E →+* E) 1 S.Lb)),
      a • S.fT v hv ⟨g.1 *ᵥ x.1, (hg x.1).1 x.2⟩ = S.fT v hv x)
    (r j : Fin n) (hr : r.1 + 1 = n) (z : AfE F E) (hz : prV (E := E) v z = g'.1 r j)
    (hzv : Valued.v (adAt F P z) ≤ 1) :
    HasRes P (adAt F P z) (if j = r then (a : 𝓞 E ⧸ P.asIdeal) else 0) := by
  have kill := fT_kill hLb hv hP hw h2 h3 hk r hr
  obtain ⟨eL, heL⟩ : ∃ e : latS (F := F) (v.adicCompletion F) (intV E v)
      (Submodule.span (𝓞 E) (dualSet (hc.sig : E →+* E) 1 S.Lb)), e.1 = ee n F E v r :=
    ⟨⟨ee n F E v r, ee_mem hLb r⟩, rfl⟩
  have key : ∀ (t : latS (F := F) (v.adicCompletion F) (intV E v)
      (Submodule.span (𝓞 E) (dualSet (hc.sig : E →+* E) 1 S.Lb))) (c : 𝓞 E),
      Valued.v (psi v P hP (t.1 r) - algebraMap E _ (algebraMap (𝓞 E) E c)) < 1 →
      S.fT v hv t = kap F v c • S.fT v hv eL := by
    intro t c h
    have e := kill (t - kap F v c • eL) (by
      have e1 : (t - kap F v c • eL).1 r = t.1 r - Formalism.UG.inclE (F := F) (v.adicCompletion F) (algebraMap (𝓞 E) E c) := by
        show t.1 r - Formalism.UG.inclE (F := F) (v.adicCompletion F) (algebraMap (𝓞 E) E c) * eL.1 r = _
        rw [heL, ee_self, mul_one]
      rw [e1, map_sub, psi_inclE]
      exact h)
    rw [map_sub, map_smul, sub_eq_zero] at e
    exact e
  have hne0 : S.fT v hv eL ≠ 0 := by
    intro h0
    apply S.fT_ne v hv
    refine LinearMap.ext fun t => ?_
    obtain ⟨y, hy⟩ : ∃ y, prV (E := E) v y = t.1 r := ⟨_, Formalism.UG.P.afsplit_prV_IE v _⟩
    have hvz : Valued.v (adAt F P y) ≤ 1 := by
      rw [← psi_prV v P hP, hy]
      exact val_coord_le hLb hP h3 t.2 r
    obtain ⟨c, hc'⟩ := exists_res P y hvz
    rw [key t c (by rw [← hy, psi_prV]; exact hc'), h0, smul_zero, LinearMap.zero_apply]
  have hker : ∀ i ∈ P.asIdeal, kap F v i • S.fT v hv eL = 0 := by
    intro i hi
    rw [← map_smul]
    refine kill _ ?_
    have e2 : (kap F v i • eL).1 r = Formalism.UG.inclE (F := F) (v.adicCompletion F) (algebraMap (𝓞 E) E i) := by
      show Formalism.UG.inclE (F := F) (v.adicCompletion F) (algebraMap (𝓞 E) E i) * eL.1 r = _
      rw [heL, ee_self, mul_one]
    rw [e2, psi_inclE]
    exact val_lt_one hi
  have hdiv : ∀ d : 𝓞 E, kap F v d • S.fT v hv eL = 0 → d ∈ P.asIdeal := fun d hd =>
    mem_of_smul_eq_zero (kap F v) hne0 hker hd
  obtain ⟨ej, hej⟩ : ∃ e : latS (F := F) (v.adicCompletion F) (intV E v)
      (Submodule.span (𝓞 E) (dualSet (hc.sig : E →+* E) 1 S.Lb)), e.1 = ee n F E v j :=
    ⟨⟨ee n F E v j, ee_mem hLb j⟩, rfl⟩
  obtain ⟨x, hx1⟩ : ∃ x : latS (F := F) (v.adicCompletion F) (intV E v)
      (Submodule.span (𝓞 E) (dualSet (hc.sig : E →+* E) 1 S.Lb)), x.1 = g'.1 *ᵥ ee n F E v j :=
    ⟨⟨g'.1 *ᵥ ee n F E v j, (hg' _).1 (ee_mem hLb j)⟩, rfl⟩
  have hx := hfun x
  have e2 : (⟨g.1 *ᵥ x.1, (hg x.1).1 x.2⟩ : latS (F := F) (v.adicCompletion F) (intV E v)
      (Submodule.span (𝓞 E) (dualSet (hc.sig : E →+* E) 1 S.Lb))) = ej := by
    apply Subtype.ext
    show g.1 *ᵥ x.1 = ej.1
    rw [hx1, hej, Matrix.mulVec_mulVec, ← Units.val_mul, hgg, Units.val_one, Matrix.one_mulVec]
  rw [e2] at hx
  obtain ⟨c, hc'⟩ := exists_res P z hzv
  have hfx : S.fT v hv x = kap F v c • S.fT v hv eL := key x c (by
    have e3 : x.1 r = prV (E := E) v z := by rw [hx1, mulVec_ee, hz]
    rw [e3, psi_prV]
    exact hc')
  refine ⟨c, ?_, hc'⟩
  by_cases hjr : j = r
  · subst hjr
    rw [if_pos rfl]
    have hee : ej = eL := Subtype.ext (hej.trans heL.symm)
    have e4 : kap F v (c - (a : 𝓞 E)) • S.fT v hv eL = 0 := by
      rw [map_sub, sub_smul, ← hfx, ← hx, hee, map_intCast, Int.cast_smul_eq_zsmul, sub_self]
    have e5 := hdiv _ e4
    rw [← map_intCast (Ideal.Quotient.mk P.asIdeal) a]
    exact Ideal.Quotient.eq.2 e5
  · rw [if_neg hjr]
    have e6 := kill ej (by
      rw [hej, ee_ne hjr, map_zero]
      simp)
    rw [e6, smul_zero, hfx] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hdiv c hx.symm)
end Main
end GlobalTheory.Mem.Dil
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.Mem.Dil
theorem dia_data : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] (hc : Formalism.BasicNotions.CMData F E) (n T f : ℕ) (bad : Set (HeightOneSpectrum (𝓞 F))) (J : Matrix (Fin n) (Fin n) E) (S : Formalism.L2.Forms.StepLevel F E hc.sig J T f bad) (π : 𝓞 E) (P : HeightOneSpectrum (𝓞 E)) (v : HeightOneSpectrum (𝓞 F)) (hv : (T : 𝓞 F) ∈ v.asIdeal) (a : ℤ) (δ : UPts hc.sig J (FiniteAdeleRing (𝓞 F) F)), J = 1 → P.under (𝓞 F) = v → (∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) = v → w = P ∨ w = conjPrime₂ P) → π ∈ P.asIdeal → π ∉ P.asIdeal ^ 2 → π ∉ (conjPrime₂ P).asIdeal → (∀ x, x ∈ S.Lb ↔ ∀ j : Fin n, ∃ r : 𝓞 E, x j = (r : E) ∧ (j.1 + 1 = n → π ∣ r)) → (∀ t t' : latS (F := F) (v.adicCompletion F) (intV E v) (Submodule.span (𝓞 E) (dualSet (hc.sig : E →+* E) J S.Lb)), t'.1 = inclE (F := F) (v.adicCompletion F) (π : E) • t.1 → S.fT v hv t' = 0) → IsDia S v hv a δ → (∀ i j, δ.1.1 i j ∈ RInt F E) ∧ (∀ i j, (δ.1⁻¹).1 i j ∈ RInt F E) ∧ (∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) ≠ v → ∀ i j, adAt F w ((δ.1⁻¹).1 i j) = if i = j then 1 else 0) ∧ ∀ r j : Fin n, r.1 + 1 = n → HasRes P (adAt F P ((δ.1⁻¹).1 r j)) (if j = r then (a : 𝓞 E ⧸ P.asIdeal) else 0) := by
  intro F E _ _ _ _ _ _ hc n T f bad J S π P v hv a δ hJ hP hw h1 h2 h3 hLb0 hk hD
  subst hJ
  have hLb : IsBase S π := hLb0
  obtain ⟨hoff, -, hg, hfun⟩ := hD
  have hg' : bc (prV (E := E) v) δ.1⁻¹ ∈ stabGL (latS (F := F) (v.adicCompletion F) (intV E v)
      (Submodule.span (𝓞 E) (dualSet (hc.sig : E →+* E) 1 S.Lb))) := by
    rw [map_inv]; exact inv_mem hg
  have eP : ∀ i j, Valued.v (adAt F P (δ.1.1 i j)) ≤ 1 := fun i j => by
    have h := val_entry_le hLb hP h3 hg i j
    rw [show ((bc (prV (E := E) v) δ.1 : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) i j =
      prV (E := E) v (δ.1.1 i j) from rfl, psi_prV] at h
    exact h
  have eP' : ∀ i j, Valued.v (adAt F P ((δ.1⁻¹).1 i j)) ≤ 1 := fun i j => by
    have h := val_entry_le hLb hP h3 hg' i j
    rw [show ((bc (prV (E := E) v) δ.1⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) i j =
      prV (E := E) v ((δ.1⁻¹).1 i j) from rfl, psi_prV] at h
    exact h
  have off : ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) ≠ v → ∀ i j,
      adAt F w (δ.1.1 i j) = if i = j then 1 else 0 := fun w hwv i j =>
    adAt_of_bc_eq_one _ w (hoff _ hwv) i j
  have off' : ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) ≠ v → ∀ i j,
      adAt F w ((δ.1⁻¹).1 i j) = if i = j then 1 else 0 := fun w hwv i j =>
    adAt_of_bc_eq_one _ w (by rw [map_inv, hoff _ hwv, inv_one]) i j
  have hQ : ∀ Q ∈ ({P} : Finset (HeightOneSpectrum (𝓞 E))), conjPrime₂ Q ∉ ({P} : Finset (HeightOneSpectrum (𝓞 E))) := by
    intro Q hQ hQ'
    rw [Finset.mem_singleton] at hQ hQ'
    subst hQ
    exact h3 (by rw [hQ']; exact h1)
  have hi1 : ∀ w, conjPrime₂ w ∉ ({P} : Finset (HeightOneSpectrum (𝓞 E))) → ∀ i j, Valued.v (adAt F w (δ.1.1 i j)) ≤ 1 := by
    intro w hcw i j
    by_cases hwv : w.under (𝓞 F) = v
    · rcases hw w hwv with rfl | rfl
      · exact eP i j
      · exact absurd (Finset.mem_singleton.2 (conjP_conjP' P)) hcw
    · rw [off w hwv]
      split_ifs <;> simp
  have hi2 : ∀ w, conjPrime₂ w ∉ ({P} : Finset (HeightOneSpectrum (𝓞 E))) → ∀ i j, Valued.v (adAt F w ((δ.1⁻¹).1 i j)) ≤ 1 := by
    intro w hcw i j
    by_cases hwv : w.under (𝓞 F) = v
    · rcases hw w hwv with rfl | rfl
      · exact eP' i j
      · exact absurd (Finset.mem_singleton.2 (conjP_conjP' P)) hcw
    · rw [off' w hwv]
      split_ifs <;> simp
  have hU : δ.1 ∈ UAd hc n := δ.2
  refine ⟨PtExist.int_of_uni hQ hU hi1 hi2, PtExist.int_of_uni hQ (inv_mem hU) hi2 (by rwa [inv_inv]), off', fun r j hr => ?_⟩
  exact last_row hLb hv hP hw h2 h3 hk hg hg' (by rw [← map_mul, mul_inv_cancel, map_one]) hfun r j hr _ rfl (eP' r j)
end GlobalTheory.Mem.Dil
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Matrix
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] (hc : Formalism.BasicNotions.CMData F E) (n T f : ℕ) (bad : Set (HeightOneSpectrum (𝓞 F))) (J : Matrix (Fin n) (Fin n) E) (S : Formalism.L2.Forms.StepLevel F E hc.sig J T f bad) (π : 𝓞 E) (P : HeightOneSpectrum (𝓞 E)) (v : HeightOneSpectrum (𝓞 F)) (hv : (T : 𝓞 F) ∈ v.asIdeal) (a : ℤ) (δ : UPts hc.sig J (FiniteAdeleRing (𝓞 F) F)), J = 1 → P.under (𝓞 F) = v → (∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) = v → w = P ∨ w = conjPrime₂ P) → π ∈ P.asIdeal → π ∉ P.asIdeal ^ 2 → π ∉ (conjPrime₂ P).asIdeal → (∀ x, x ∈ S.Lb ↔ ∀ j : Fin n, ∃ r : 𝓞 E, x j = (r : E) ∧ (j.1 + 1 = n → π ∣ r)) → (∀ t t' : latS (F := F) (v.adicCompletion F) (intV E v) (Submodule.span (𝓞 E) (dualSet (hc.sig : E →+* E) J S.Lb)), t'.1 = inclE (F := F) (v.adicCompletion F) (π : E) • t.1 → S.fT v hv t' = 0) → IsDia S v hv a δ → (∀ i j, δ.1.1 i j ∈ RInt F E) ∧ (∀ i j, (δ.1⁻¹).1 i j ∈ RInt F E) ∧ (∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) ≠ v → ∀ i j, adAt F w ((δ.1⁻¹).1 i j) = if i = j then 1 else 0) ∧ ∀ r j : Fin n, r.1 + 1 = n → HasRes P (adAt F P ((δ.1⁻¹).1 r j)) (if j = r then (a : 𝓞 E ⧸ P.asIdeal) else 0) := by
  first | exact @GlobalTheory.Mem.Dil.dia_data | exact GlobalTheory.Mem.Dil.dia_data | (intros; apply GlobalTheory.Mem.Dil.dia_data <;> assumption)
