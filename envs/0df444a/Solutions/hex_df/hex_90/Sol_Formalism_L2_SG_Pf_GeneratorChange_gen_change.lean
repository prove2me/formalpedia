-- Prove2me | solution 1 for Formalism.L2.SG.Pf.GeneratorChange.gen_change
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:56:11.959896+00:00
-- url     : https://prove2.me/submissions/38fd9a88-728d-4b22-9b50-b7cae75fc497

import Mathlib
import Definitions.hex_05.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LastCoordMem
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_a2.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocRealAtOrd
import Definitions.hex_bd.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GeneratorChange
import Theorems.hex_5b.hex_3f.Thm_Formalism_L2_SG_Pf_GeneratorChange_comb_add
import Theorems.hex_90.hex_58.Thm_Formalism_L2_SG_Pf_GeneratorChange_comb_comb
import Theorems.hex_d5.hex_44.Thm_Formalism_L2_SG_Pf_GeneratorChange_comb_mem_spanE
import Theorems.hex_3c.hex_be.Thm_Formalism_L2_SG_Pf_GeneratorChange_comb_mem_spanO
import Theorems.hex_2a.hex_bd.Thm_Formalism_L2_SG_Pf_GeneratorChange_comb_one
import Theorems.hex_10.hex_3e.Thm_Formalism_L2_SG_Pf_GeneratorChange_comb_smul
import Theorems.hex_4a.hex_23.Thm_Formalism_L2_SG_Pf_GeneratorChange_comb_sub_mat
import Theorems.hex_26.hex_61.Thm_Formalism_L2_SG_Pf_GeneratorChange_dl_comb
import Theorems.hex_44.hex_79.Thm_Formalism_L2_SG_Pf_GeneratorChange_frame_comb
import Theorems.hex_de.hex_04.Thm_Formalism_L2_SG_Pf_GeneratorChange_linInd_comb
import Theorems.hex_c8.hex_3f.Thm_Formalism_L2_SG_Pf_GeneratorChange_prim_comb
import Theorems.hex_a5.hex_6a.Thm_Formalism_L2_SG_Pf_GeneratorChange_smulLat_mem
import Theorems.hex_89.hex_ba.Thm_Formalism_L2_SG_Pf_GeneratorChange_spanE_comb_le
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 2000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.GeneratorChange
open Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.L2.SG.Pf.AtPt
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
open Formalism.L2.SG.Pf.BBTie
variable {r : ℕ}
set_option maxHeartbeats 2000000
theorem solution (t : Term V M r) (C Ci : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (hC0 : ∀ a b, b < a → C a b = 0)
    (hC1 : ∀ a, C a a = 1) (hCO : ∀ a b, C a b ∈ M.L.O) (hCiO : ∀ a b, Ci a b ∈ M.L.O) (hCCi : C * Ci = 1)
    (hCiC : Ci * C = 1) (hAdm : ∀ g, M.split = some g → H.Admissible g (chg t (comb C t.f')))
    (hgen : H.IsGeneric t) : H.IsGeneric (chg t (comb C t.f')) := by
  obtain ⟨⟨hSD, hF, hF', hD1, hG, hmodeG⟩, hMM⟩ := hgen
  have hDl : ∀ l, H.Dl t.f (comb C t.f') l = H.Dl t.f t.f' l := dl_comb H t.f t.f' C hC0 hC1
  refine ⟨⟨hSD, hF, frame_comb H t.abelian₂ t.f' t.T' C Ci hC0 hC1 hCO hCiO hCCi hCiC hF', ?_, ?_, ?_⟩, ?_⟩
  · show IsUnit (H.Dl t.f (comb C t.f') (r + 1)); rw [hDl]; exact hD1
  · show H.Gdet t.f (comb C t.f') t.T t.T' ≠ 0
    unfold HermSp.Gdet; rw [hDl, hDl]; exact hG
  · intro g hg
    obtain ⟨h1, h2, -⟩ := hmodeG g hg
    exact ⟨h1, h2, hAdm g hg⟩
  · rcases hM : M.split with _ | g
    ·
      have hMM' : H.Prim t.abelian₂ (Sum.elim t.f t.f') := by simpa only [HermSp.MMfam, hM] using hMM
      show H.Prim t.abelian₂ (H.MMfam (chg t (comb C t.f')))
      simp only [HermSp.MMfam, hM]
      have e : (Sum.elim t.f (comb C t.f') : Fin (r + 1) ⊕ Fin (r + 1) → V) =
          comb (Matrix.fromBlocks 1 0 0 C) (Sum.elim t.f t.f') := by
        funext k
        rcases k with a | b
        · simp [comb, Matrix.fromBlocks, Fintype.sum_sum_type, Matrix.one_apply]
        · simp [comb, Matrix.fromBlocks, Fintype.sum_sum_type]
      show H.Prim t.abelian₂ (Sum.elim t.f (comb C t.f'))
      rw [e]
      refine prim_comb H _ _ _ (Matrix.fromBlocks 1 0 0 Ci) ?_ ?_ ?_ ?_ hMM'
      · rintro (i | i) (k | k) <;> simp [Matrix.fromBlocks, Matrix.one_apply] <;> first | (split_ifs <;> simp) | exact hCO _ _
      · rintro (i | i) (k | k) <;> simp [Matrix.fromBlocks, Matrix.one_apply] <;> first | (split_ifs <;> simp) | exact hCiO _ _
      · rw [Matrix.fromBlocks_multiply]; simp [hCCi, Matrix.fromBlocks_one]
      · rw [Matrix.fromBlocks_multiply]; simp [hCiC, Matrix.fromBlocks_one]
    ·
      set κ : E := algebraMap F E ((g.q : F)⁻¹) with hκdef
      set κ' : E := algebraMap F E (g.q : F) with hκ'def
      have hq0 : (g.q : F) ≠ 0 := fun h => g.q_irr.ne_zero (Subtype.ext h)
      have hκκ' : κ * κ' = 1 := by rw [hκdef, hκ'def, ← map_mul, inv_mul_cancel₀ hq0, map_one]
      have hMM' : H.Prim t.abelian₂ (Sum.elim t.f (fun a => κ • (t.f' a - t.f a))) := by
        simpa only [HermSp.MMfam, hM] using hMM
      simp only [HermSp.MMfam, hM]
      show H.Prim t.abelian₂ (Sum.elim t.f (fun a => κ • (comb C t.f' a - t.f a)))
      set m : Fin (r + 1) → V := fun a => κ • (t.f' a - t.f a) with hmdef
      set m'' : Fin (r + 1) → V := fun a => κ • (comb C t.f' a - t.f a) with hm''def
      have hsub : ∀ (A : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (v w : Fin (r + 1) → V),
          comb A (v - w) = comb A v - comb A w := by
        intro A v w; funext k; simp only [comb, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
      have hrel : m'' = comb C m + κ • comb (C - 1) t.f := by
        have e1 : m = κ • (t.f' - t.f) := rfl
        have e2 : m'' = κ • (comb C t.f' - t.f) := rfl
        rw [e1, e2, comb_smul, hsub, comb_sub_mat, comb_one, ← smul_add]
        congr 1
        abel
      have hciM : comb Ci m'' = m + κ • comb (1 - Ci) t.f := by
        rw [hrel, comb_add, comb_comb, hCCi, comb_one, comb_smul, comb_comb, Matrix.sub_mul, hCCi, Matrix.one_mul]
      have hm''L : ∀ b, m'' b ∈ t.abelian₂ := by
        intro b
        obtain ⟨y, hy, hxy⟩ := smulLat_mem H (hAdm g hM b)
        have e : m'' b = y := by
          show κ • (comb C t.f' b - t.f b) = y
          have : comb C t.f' b - t.f b = κ' • y := hxy
          rw [this, smul_smul, hκκ', one_smul]
        rw [e]; exact hy
      set v : Fin (r + 1) ⊕ Fin (r + 1) → V := Sum.elim t.f m with hvdef
      set w : Fin (r + 1) ⊕ Fin (r + 1) → V := Sum.elim t.f m'' with hwdef
      set A : Matrix (Fin (r + 1) ⊕ Fin (r + 1)) (Fin (r + 1) ⊕ Fin (r + 1)) E :=
        Matrix.fromBlocks 1 (κ • (C - 1)) 0 C with hAdef
      set B' : Matrix (Fin (r + 1) ⊕ Fin (r + 1)) (Fin (r + 1) ⊕ Fin (r + 1)) E :=
        Matrix.fromBlocks 1 (-(κ • (C - 1)) * Ci) 0 Ci with hB'def
      have hB'A : B' * A = 1 := by
        rw [hB'def, hAdef, Matrix.fromBlocks_multiply]
        simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
          hCiC, Matrix.mul_assoc, Matrix.neg_mul, neg_add_cancel]
        rw [add_neg_cancel, Matrix.fromBlocks_one]
      have hwA : w = comb A v := by
        funext k
        rcases k with a | b
        · simp [hwdef, hvdef, hAdef, comb, Matrix.fromBlocks, Fintype.sum_sum_type, Matrix.one_apply]
        · have h1 := congrFun hrel b
          simp only [hwdef, hvdef, hAdef, comb, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
            Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂] at h1 ⊢
          rw [h1]
          simp only [comb, Finset.smul_sum, Matrix.smul_apply, smul_eq_mul, mul_smul, Pi.add_apply, Pi.smul_apply]
          abel
      rw [hwA]
      refine ⟨fun k => ?_, linInd_comb A B' hB'A v hMM'.2.1, fun x hx hxE => ?_⟩
      · rw [← hwA]
        rcases k with a | b
        · exact hF.1.1 a
        · exact hm''L b
      · have hx' : x ∈ Submodule.span E (Set.range v) := spanE_comb_le A v hxE
        have hxO := hMM'.2.2 x hx hx'
        rw [← hwA]
        refine (Submodule.span_le.2 ?_) hxO
        rintro _ ⟨k, rfl⟩
        rcases k with i | j
        · exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
        · have hrw : Set.range m'' ⊆ Set.range w := by rintro _ ⟨b, rfl⟩; exact ⟨Sum.inr b, rfl⟩
          have hrf : Set.range t.f ⊆ Set.range w := by rintro _ ⟨b, rfl⟩; exact ⟨Sum.inl b, rfl⟩
          have hc : comb Ci m'' j ∈ Submodule.span M.L.O (Set.range w) :=
            Submodule.span_mono hrw (comb_mem_spanO Ci hCiO m'' j)
          have hcL : comb Ci m'' j ∈ t.abelian₂ :=
            (Submodule.span_le.2 (by rintro _ ⟨b, rfl⟩; exact hm''L b)) (comb_mem_spanO Ci hCiO m'' j)
          have hyL : (κ • comb (1 - Ci) t.f) j ∈ t.abelian₂ := by
            have e : (κ • comb (1 - Ci) t.f) j = comb Ci m'' j - m j := by
              rw [hciM, Pi.add_apply]; abel
            rw [e]; exact sub_mem hcL (hMM'.1 (Sum.inr j))
          have hyE : (κ • comb (1 - Ci) t.f) j ∈ Submodule.span E (Set.range t.f) :=
            Submodule.smul_mem _ _ (comb_mem_spanE _ t.f j)
          have hyO := Submodule.span_mono hrf (hF.1.2.2 _ hyL hyE)
          have e : v (Sum.inr j) = comb Ci m'' j - (κ • comb (1 - Ci) t.f) j := by
            show m j = _
            rw [hciM, Pi.add_apply]; abel
          rw [e]
          exact sub_mem hc hyO
