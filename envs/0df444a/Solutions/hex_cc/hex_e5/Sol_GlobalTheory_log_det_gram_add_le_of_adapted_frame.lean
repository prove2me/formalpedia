-- Prove2me | solution 1 for GlobalTheory.log_det_gram_add_le_of_adapted_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:09:33.154467+00:00
-- url     : https://prove2.me/submissions/42228925-3d1f-4f21-bb04-fc94c9a6017c

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_5d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogDetGramAppendLe
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_det_mul_det_le_of_fromBlocks_sub_posSemidef
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_18.hex_86.Thm_ReciprocityTheory_GeometryOfNumbersTheory_posDef_det_re_pos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
open GlobalTheory
open Matrix
namespace GlobalTheory
theorem _root_.solution (K : Type) [Field K] [NumberField K] (m m' : ℕ)
    (h : HermFam K (Fin m → K)) (h' : HermFam K (Fin m' → K))
    (q : (Fin m → K) →ₗ[K] (Fin m' → K)) (C : ℝ) (hC : 0 < C) (σ : K →+* ℂ) (s t : ℕ)
    (a : Fin s → Fin m → K) (b : Fin t → Fin m → K)
    (hab : LinearIndependent K (Fin.append a b)) (hqb : LinearIndependent K (q ∘ b))
    (hqa : ∀ i, q (a i) = 0)
    (hpsd : ((C : ℂ) • h.gram σ (Fin.append a b) -
      h'.gram σ (q ∘ Fin.append a b)).PosSemidef) :
    Real.log (h.gram σ a).det.re + Real.log (h'.gram σ (q ∘ b)).det.re ≤
      Real.log (h.gram σ (Fin.append a b)).det.re + t * Real.log C := by
  have ha : LinearIndependent K a := by
    have := hab.comp (Fin.castAdd t) (Fin.castAdd_injective s t)
    have e : Fin.append a b ∘ Fin.castAdd t = a := by funext i; simp
    rwa [e] at this
  have hA : (h.gram σ a).PosDef := h.posDef σ _ _ ha
  have hM : (h.gram σ (Fin.append a b)).PosDef := h.posDef σ _ _ hab
  have hB : (h'.gram σ (q ∘ b)).PosDef := h'.posDef σ _ _ hqb
  have hz : ∀ x, h'.form σ x 0 = 0 := fun x => by
    simpa using h'.smul_right σ 0 x 0
  have hz' : ∀ x, h'.form σ 0 x = 0 := fun x => by
    rw [← h'.conj_symm, hz, map_zero]
  have hCc : (0 : ℂ) < (C : ℂ) := by exact_mod_cast hC
  set N := (C : ℂ) • h.gram σ (Fin.append a b) with hN
  have hE : N.submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks ((C : ℂ) • h.gram σ a) (N.submatrix (Fin.castAdd t) (Fin.natAdd s))
        (N.submatrix (Fin.natAdd s) (Fin.castAdd t))
        (N.submatrix (Fin.natAdd s) (Fin.natAdd s)) := by
    ext (i | i) (j | j) <;> simp [hN, HermFam.gram]
  have hE' : (N - h'.gram σ (q ∘ Fin.append a b)).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks ((C : ℂ) • h.gram σ a) (N.submatrix (Fin.castAdd t) (Fin.natAdd s))
        (N.submatrix (Fin.natAdd s) (Fin.castAdd t))
        (N.submatrix (Fin.natAdd s) (Fin.natAdd s) - h'.gram σ (q ∘ b)) := by
    ext (i | i) (j | j) <;> simp [hN, HermFam.gram, hqa, hz, hz']
  have hP := hpsd.submatrix (finSumFinEquiv : Fin s ⊕ Fin t → Fin (s + t))
  rw [hE'] at hP
  have key := det_mul_det_le_of_fromBlocks_sub_posSemidef (hA.smul hCc) hB hP
  rw [← hE, det_submatrix_equiv_self, hN, det_smul, det_smul, Fintype.card_fin, Fintype.card_fin,
    ← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    pow_add] at key
  have pA := (posDef_det_re_pos hA).1
  have pB := (posDef_det_re_pos hB).1
  have pM := (posDef_det_re_pos hM).1
  have key2 : (h.gram σ a).det.re * (h'.gram σ (q ∘ b)).det.re ≤
      (h.gram σ (Fin.append a b)).det.re * C ^ t := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hC s)
    calc _ = C ^ s * (h.gram σ a).det.re * (h'.gram σ (q ∘ b)).det.re := by ring
      _ ≤ _ := key
      _ = _ := by ring
  rw [← Real.log_mul pA.ne' pB.ne', ← Real.log_pow, ← Real.log_mul pM.ne' (pow_pos hC t).ne']
  exact Real.log_le_log (mul_pos pA pB) key2
end GlobalTheory
