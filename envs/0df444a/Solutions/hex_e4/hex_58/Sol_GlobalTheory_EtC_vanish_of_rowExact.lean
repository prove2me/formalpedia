-- Prove2me | solution 1 for GlobalTheory.EtC.vanish_of_rowExact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T15:07:26.465779+00:00
-- url     : https://prove2.me/submissions/6130567d-9776-44d4-9fbc-dbadb7b485bf

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_c4.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainClassesBasicProperties
import Definitions.hex_06.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiscreteSpaceCocycleVanishingPos
import Definitions.hex_7b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyComplexOfSheafCocycleClassProperties
import Definitions.hex_27.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafBasicProperti
import Definitions.hex_2b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCohomologyEqZeroOfSimplicialRowExact
import Theorems.hex_8a.hex_29.Thm_GlobalTheory_EtC_RowVanish_dcl_bd
import Theorems.hex_6c.hex_6b.Thm_GlobalTheory_EtC_RowVanish_dcl_eq_zero
import Theorems.hex_fb.hex_40.Thm_GlobalTheory_EtC_RowVanish_rowD_dcl
import Theorems.hex_33.hex_aa.Thm_GlobalTheory_EtC_RowVanish_dcl_surj
import Theorems.hex_83.hex_44.Thm_GlobalTheory_EtC_RowVanish_dcl_congr
import Theorems.hex_e3.hex_bf.Thm_GlobalTheory_EtC_RowVanish_dcl_sub
import Theorems.hex_be.hex_65.Thm_GlobalTheory_EtC_RowVanish_clear_step
import Theorems.hex_ab.hex_01.Thm_GlobalTheory_EtC_ClsBasic_chainsXIso_nat
import Theorems.hex_21.hex_fb.Thm_GlobalTheory_EtC_ClsBasic_chains_d
import Theorems.hex_a5.hex_a1.Thm_GlobalTheory_EtC_HCElements_chains_X_isZero
import Theorems.hex_54.hex_d3.Thm_GlobalTheory_EtC_res_basic
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.GmStep
noncomputable section
open GlobalTheory.EtC.RowVanish GlobalTheory.EtC.ClsBasic GlobalTheory.EtC.HCElements
namespace GlobalTheory.EtC
theorem _root_.solution : ∀ (R : Type) [CommRing R] (F : Shv R) (E : Spc) (P : PSh) (g : disc.obj P ⟶ E),
    IsIso (g.app (op ⦋0⦌)) →
    ∀ (n : ℕ) (x : H R E F n), pull R g F n x = 0 →
    (∀ p : ℕ, p + 1 ≤ n → RowExact R E F ((n : ℤ) - ((p + 1 : ℕ) : ℤ)) p) → x = 0 := by
  intro R _ F E P g hg n x hx hrow
  obtain ⟨-, hneg, -, -, -, hpos⟩ := GlobalTheory.EtC.res_basic R F
  have key : ∀ k : ℕ, k ≤ n + 1 → ∃ z : Cocycle ((chains R).obj E) (res R F) n, CohomologyClass.mk z = x ∧
      ∀ p q (hpq : p + (n : ℤ) = q), -(k : ℤ) < p → z.1.v p q hpq = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨z, rfl⟩ := x.mk_surjective
      exact ⟨z, rfl, fun p q hpq hp => (hpos E p (by omega)).eq_of_src _ _⟩
    | succ k ih =>
      intro hk
      obtain ⟨z, hz, hv⟩ := ih (by omega)
      rcases k with _ | p
      · subst hz
        have hx' : CohomologyClass.mk (zcomp (Cocycle.ofHom ((chains R).map g)) z (zero_add _)) = 0 := hx
        rw [CohomologyClass.mk_eq_zero_iff, mem_coboundaries_iff _ ((n : ℤ) - 1) (by omega)] at hx'
        obtain ⟨β, hβ⟩ := hx'
        have e := Cochain.congr_v hβ (-((0 : ℕ) : ℤ)) n (by simp)
        rw [δ_v ((n : ℤ) - 1) n (by omega) β _ n _ ((n : ℤ) - 1) (-((0 : ℕ) : ℤ) + 1) (by omega) rfl,
          (chains_X_isZero R _ (-((0 : ℕ) : ℤ) + 1) (by simp)).eq_of_tgt (((chains R).obj (disc.obj P)).d _ _) 0,
          zero_comp, smul_zero, add_zero] at e
        change _ = ((Cochain.ofHom ((chains R).map g)).comp z.1 (zero_add _)).v _ _ _ at e
        rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v] at e
        haveI : IsIso (((chains R).map g).f (-((0 : ℕ) : ℤ))) := by
          have h := chainsXIso_nat (R := R) g 0
          rw [← Iso.eq_comp_inv] at h
          rw [h]
          infer_instance
        let γ : Cochain ((chains R).obj E) (res R F) ((n : ℤ) - 1) :=
          Cochain.single (p := -((0 : ℕ) : ℤ)) (q := (n : ℤ) - 1)
            (inv (((chains R).map g).f (-((0 : ℕ) : ℤ))) ≫ β.v (-((0 : ℕ) : ℤ)) ((n : ℤ) - 1) (by omega)) ((n : ℤ) - 1)
        refine clear_step z 0 hv γ (fun p q hpq hp => (hpos E p (by omega)).eq_of_src _ _) (fun q hpq => ?_)
        obtain rfl : q = (n : ℤ) := by omega
        rw [δ_v ((n : ℤ) - 1) n (by omega) γ _ n hpq ((n : ℤ) - 1) (-((0 : ℕ) : ℤ) + 1) (by omega) rfl,
          (hpos E (-((0 : ℕ) : ℤ) + 1) (by simp)).eq_of_tgt (((chains R).obj E).d _ _) 0, zero_comp, smul_zero, add_zero,
          Cochain.single_v, Category.assoc, e, IsIso.inv_hom_id_assoc]
      · subst hz
        obtain ⟨S, hS⟩ : ∃ S : ℤ, S = (n : ℤ) - ((p + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
        have hrowp := hrow p (by omega)
        rw [← hS] at hrowp
        let t : (free R).obj (E.obj (op ⦋p + 1⦌)) ⟶ (res R F).X S :=
          (chainsXIso R E (p + 1)).inv ≫ z.1.v (-((p + 1 : ℕ) : ℤ)) S (by omega)
        have ht : t ≫ (res R F).d S (S + 1) = 0 := by
          have e := Cochain.congr_v (Cocycle.δ_eq_zero z ((n : ℤ) + 1)) (-((p + 1 : ℕ) : ℤ)) (S + 1) (by omega)
          rw [δ_v (n : ℤ) ((n : ℤ) + 1) rfl _ _ _ _ S (-((p + 1 : ℕ) : ℤ) + 1) (by omega) rfl,
            hv (-((p + 1 : ℕ) : ℤ) + 1) _ _ (by omega), comp_zero, smul_zero, add_zero, Cochain.zero_v] at e
          simp only [t, Category.assoc, e, comp_zero]

        let D1 : (free R).obj (E.obj (op ⦋p + 1 + 1⦌)) ⟶ (free R).obj (E.obj (op ⦋p + 1⦌)) :=
          ∑ i : Fin (p + 1 + 2), (-1 : ℤ) ^ (i : ℕ) • (free R).map (E.δ i)
        have hb : D1 ≫ t = ((-(((n : ℤ) + 1).negOnePow : ℤ)) • ((chainsXIso R E (p + 1 + 1)).inv ≫
            z.1.v (-((p + 1 + 1 : ℕ) : ℤ)) (S - 1) (by omega))) ≫ (res R F).d (S - 1) S := by
          have e := Cochain.congr_v (Cocycle.δ_eq_zero z ((n : ℤ) + 1)) (-((p + 1 + 1 : ℕ) : ℤ)) S (by omega)
          rw [δ_v (n : ℤ) ((n : ℤ) + 1) rfl _ _ _ _ (S - 1) (-((p + 1 : ℕ) : ℤ)) (by omega) (by omega),
            chains_d E (p + 1), Cochain.zero_v, Units.smul_def] at e
          have e2 := eq_neg_of_add_eq_zero_right e
          apply (cancel_epi (chainsXIso R E (p + 1 + 1)).hom).1
          have e3 := congrArg (fun f => (((n : ℤ) + 1).negOnePow : ℤ) • f) e2
          simp only [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] at e3
          simp only [D1, t, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc, Iso.hom_inv_id_assoc,
            smul_neg, neg_smul, Preadditive.neg_comp, Preadditive.comp_neg] at e3 ⊢
          rw [← e3]
        have hD1 : (D1 ≫ t) ≫ (res R F).d S (S + 1) = 0 := by rw [Category.assoc, ht, comp_zero]
        have hc0 : rowD R E F S (p + 1) (dcl _ S t ht) = 0 := by
          rw [rowD_dcl E S (p + 1) t ht hD1]
          rw [dcl_congr _ S hb hD1 (by rw [← hb]; exact hD1)]
          exact dcl_bd _ S _ _
        obtain ⟨w, hw⟩ := hrowp _ hc0
        obtain ⟨s, hs, rfl⟩ := dcl_surj _ S w
        let D0 : (free R).obj (E.obj (op ⦋p + 1⦌)) ⟶ (free R).obj (E.obj (op ⦋p⦌)) :=
          ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • (free R).map (E.δ i)
        have hD0 : (D0 ≫ s) ≫ (res R F).d S (S + 1) = 0 := by rw [Category.assoc, hs, comp_zero]
        rw [rowD_dcl E S p s hs hD0] at hw
        have hdiff : dcl _ S (t - D0 ≫ s) (by rw [Preadditive.sub_comp, ht, hD0, sub_zero]) = 0 := by
          rw [dcl_sub _ S t (D0 ≫ s) ht hD0, ← hw, sub_self]
        obtain ⟨u, hu⟩ := dcl_eq_zero _ S _ _ hdiff
        let ε : ℤˣ := (n : ℤ).negOnePow
        let γ : Cochain ((chains R).obj E) (res R F) ((n : ℤ) - 1) :=
          Cochain.single (p := -((p + 1 : ℕ) : ℤ)) (q := S - 1) ((chainsXIso R E (p + 1)).hom ≫ u) ((n : ℤ) - 1) +
            ε • Cochain.single (p := -((p : ℕ) : ℤ)) (q := S) ((chainsXIso R E p).hom ≫ s) ((n : ℤ) - 1)
        have htz : z.1.v (-((p + 1 : ℕ) : ℤ)) S (by omega) =
            (chainsXIso R E (p + 1)).hom ≫ (u ≫ (res R F).d (S - 1) S + D0 ≫ s) := by
          rw [← hu, sub_add_cancel]
          simp only [t, Iso.hom_inv_id_assoc]
        refine clear_step z (p + 1) hv γ (fun p' q hpq hp' => ?_) (fun q hpq => ?_)
        · rcases eq_or_ne p' (-((p : ℕ) : ℤ)) with h | h
          · subst h
            obtain rfl : q = S + 1 := by omega
            rw [δ_v ((n : ℤ) - 1) n (by omega) γ _ _ hpq S (-((p : ℕ) : ℤ) + 1) (by omega) rfl]
            simp (disch := omega) only [γ, Cochain.add_v, Cochain.units_smul_v, Cochain.single_v_eq_zero,
              Cochain.single_v, smul_zero, add_zero, zero_add, comp_zero]
            rw [Units.smul_def, Preadditive.zsmul_comp, Category.assoc, hs, comp_zero, smul_zero]
          · rw [δ_v ((n : ℤ) - 1) n (by omega) γ _ _ hpq (q - 1) (p' + 1) (by omega) rfl]
            simp (disch := omega) only [γ, Cochain.add_v, Cochain.units_smul_v, Cochain.single_v_eq_zero,
              smul_zero, add_zero, zero_add, comp_zero, zero_comp]
        · have hq : S = q := by omega
          subst hq
          rw [δ_v ((n : ℤ) - 1) n (by omega) γ _ _ hpq (S - 1) (-((p : ℕ) : ℤ)) (by omega) (by omega), chains_d E p]
          simp (disch := omega) only [γ, Cochain.add_v, Cochain.units_smul_v, Cochain.single_v_eq_zero,
            Cochain.single_v, smul_zero, add_zero, zero_add]
          rw [htz, Units.smul_def, Units.smul_def, Preadditive.comp_zsmul, smul_smul, ← Units.val_mul,
            Int.units_mul_self, Units.val_one, one_smul]
          simp only [D0, Category.assoc, Iso.inv_hom_id_assoc, Preadditive.comp_add]
  obtain ⟨z, hz, hv⟩ := key (n + 1) le_rfl
  have h0 : z = 0 := Cocycle.ext (Cochain.ext _ _ fun p q hpq => by
    by_cases hp : -((n + 1 : ℕ) : ℤ) < p
    · exact hv p q hpq hp
    · exact (hneg q (by omega)).eq_of_tgt _ _)
  rw [← hz, h0]
  rfl
end GlobalTheory.EtC
