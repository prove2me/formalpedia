-- Prove2me | solution 1 for GlobalTheory.T.exists_trigPolynomial_annihilating_adelicSchwartz
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:28:44.898233+00:00
-- url     : https://prove2.me/submissions/462a76bf-1005-4734-9912-e160754d5be0

import Mathlib
import Definitions.hex_d3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTrigPolynomialAnnihilatingAdelicSchwartz
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_f9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTrigPolynomialAnnihilatingAdelicSchwartzStatement
import Theorems.hex_d8.hex_5b.Thm_GlobalTheory_FinTrig_chi_mem
import Theorems.hex_66.hex_58.Thm_GlobalTheory_FinTrig_dot_eq_vecFin
import Theorems.hex_cb.hex_a6.Thm_GlobalTheory_FinTrig_exists_of_mem_TP
import Theorems.hex_71.hex_a6.Thm_GlobalTheory_FinTrig_fst_eq_zero
import Theorems.hex_16.hex_5d.Thm_GlobalTheory_FinTrig_inv_level
import Theorems.hex_93.hex_f3.Thm_GlobalTheory_FinTrig_isOpen_lev
import Theorems.hex_c4.hex_82.Thm_GlobalTheory_FinTrig_lev_zero
import Theorems.hex_5c.hex_2b.Thm_GlobalTheory_FinTrig_one_mem_TP
import Theorems.hex_53.hex_5d.Thm_GlobalTheory_FinTrig_prod_mem_TP
import Theorems.hex_ab.hex_a8.Thm_GlobalTheory_FinTrig_vecFin_add
import Theorems.hex_28.hex_94.Thm_GlobalTheory_FinTrig_vecFin_zero
import Theorems.hex_8b.hex_61.Thm_GlobalTheory_StdCharSep_mem_of_dual
import Theorems.hex_4b.hex_c1.Thm_GlobalTheory_StdCharSep_psi_int_mul
import Theorems.hex_62.hex_75.Thm_GlobalTheory_StdCharSep_trace_int_of_psi
import Theorems.hex_eb.hex_89.Thm_GroundTheory_Global_coe_mem_adicCompletionIntegers_iff
import Theorems.hex_da.hex_35.Thm_GroundTheory_Global_exists_sub_mem_integralFiniteAdeles
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
namespace GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform nonZeroDivisors
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}
end
end GroundTheory.Global
end
section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace GlobalTheory.StdCharSep
variable {F : Type} [Field F] [NumberField F]
theorem exists_sep : ∀ {F : Type} [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsStd ψ →
    ∀ b : FiniteAdeleRing (𝓞 F) F, ¬ (∀ v : HeightOneSpectrum (𝓞 F), b v ∈ v.adicCompletionIntegers F) →
    ∃ s : F, ψ (((0 : InfiniteAdeleRing F), b * algebraMap F (FiniteAdeleRing (𝓞 F) F) s) : AF F) ≠ 1 ∧
      ∀ w : FiniteAdeleRing (𝓞 F) F, (∀ v : HeightOneSpectrum (𝓞 F), w v ∈ v.adicCompletionIntegers F) →
        ψ (((0 : InfiniteAdeleRing F), w * algebraMap F (FiniteAdeleRing (𝓞 F) F) s) : AF F) = 1 := by
  intro F _ _ ψ hψ b hb
  by_contra H
  obtain ⟨k, hk⟩ := GroundTheory.Global.exists_sub_mem_integralFiniteAdeles (R := 𝓞 F) b
  have hbk : b = algebraMap F (Af F) k + (b - algebraMap F (FiniteAdeleRing (𝓞 F) F) k) := by abel
  obtain ⟨o, ho⟩ := mem_of_dual k (fun s hs => by
    have hb1 : ψ (pairA F 0 (b * algebraMap F (Af F) s)) = 1 := by
      by_contra hne
      exact H ⟨s, hne, fun w hw => psi_int_mul hψ s hs w hw⟩
    have hc1 := psi_int_mul hψ s hs _ hk
    have e : pairA F 0 (b * algebraMap F (Af F) s) = pairA F 0 (algebraMap F (Af F) (k * s)) +
        pairA F 0 ((b - algebraMap F (FiniteAdeleRing (𝓞 F) F) k) * algebraMap F (Af F) s) := by
      refine Prod.ext (add_zero 0).symm ?_
      show b * algebraMap F (Af F) s = algebraMap F (Af F) (k * s) +
        (b - algebraMap F (FiniteAdeleRing (𝓞 F) F) k) * algebraMap F (Af F) s
      rw [map_mul]
      ring
    rw [e, AddChar.map_add_eq_mul, hc1, mul_one] at hb1
    exact trace_int_of_psi hψ _ hb1)
  apply hb
  intro v
  rw [hbk]
  refine add_mem ?_ (hk v)
  show ((k : F) : v.adicCompletion F) ∈ v.adicCompletionIntegers F
  rw [← ho]
  exact GroundTheory.Global.coe_algebraMap_mem_adicCompletionIntegers v o
end GlobalTheory.StdCharSep
end
section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.standardChar_separates_integralFiniteAdeles : ∀ {F : Type} [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsStd ψ →
    ∀ b : FiniteAdeleRing (𝓞 F) F, ¬ (∀ v : HeightOneSpectrum (𝓞 F), b v ∈ v.adicCompletionIntegers F) →
    ∃ s : F, ψ (((0 : InfiniteAdeleRing F), b * algebraMap F (FiniteAdeleRing (𝓞 F) F) s) : AF F) ≠ 1 ∧
      ∀ w : FiniteAdeleRing (𝓞 F) F, (∀ v : HeightOneSpectrum (𝓞 F), w v ∈ v.adicCompletionIntegers F) →
        ψ (((0 : InfiniteAdeleRing F), w * algebraMap F (FiniteAdeleRing (𝓞 F) F) s) : AF F) = 1 := by
  first | exact @GlobalTheory.StdCharSep.exists_sep | exact GlobalTheory.StdCharSep.exists_sep | (intros; apply GlobalTheory.StdCharSep.exists_sep <;> assumption)
end
section
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
noncomputable section
namespace GlobalTheory.FinTrig
theorem sep_char : ∀ {F : Type} [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsStd ψ →
    ∀ b : FiniteAdeleRing (𝓞 F) F, ¬ (∀ v : HeightOneSpectrum (𝓞 F), b v ∈ v.adicCompletionIntegers F) →
    ∃ s : F, ψ (((0 : InfiniteAdeleRing F), b * algebraMap F (FiniteAdeleRing (𝓞 F) F) s) : AF F) ≠ 1 ∧
      ∀ w : FiniteAdeleRing (𝓞 F) F, (∀ v : HeightOneSpectrum (𝓞 F), w v ∈ v.adicCompletionIntegers F) →
        ψ (((0 : InfiniteAdeleRing F), w * algebraMap F (FiniteAdeleRing (𝓞 F) F) s) : AF F) = 1 := GlobalTheory.T.standardChar_separates_integralFiniteAdeles
end GlobalTheory.FinTrig
end
end
section
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
noncomputable section
namespace GlobalTheory.FinTrig
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
local notation "Ô" => GroundTheory.Global.integralFiniteAdeles (𝓞 F) F
theorem exists_sep (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ) (d : 𝓞 F) (a : κ → FiniteAdeleRing (𝓞 F) F)
    (ha : ¬ Lev d a) : ∃ q ∈ (Q0 : Set (κ → AF F)), ψ (vecFin a ⬝ᵥ q) ≠ 1 ∧
      ∀ u, Lev d u → ψ (vecFin u ⬝ᵥ q) = 1 := by
  classical
  simp only [Lev, not_forall] at ha
  obtain ⟨i, hi⟩ := ha
  obtain ⟨s, hs1, hs2⟩ := sep_char ψ hψ _ hi
  set c : AF F := ((0 : InfiniteAdeleRing F), algebraMap F (FiniteAdeleRing (𝓞 F) F) ((d : F)⁻¹ * s))
  have key : ∀ u : κ → FiniteAdeleRing (𝓞 F) F, vecFin u ⬝ᵥ Pi.single i c =
      ((0 : InfiniteAdeleRing F), algebraMap F (FiniteAdeleRing (𝓞 F) F) ((d : F)⁻¹) * u i *
        algebraMap F (FiniteAdeleRing (𝓞 F) F) s) := by
    intro u
    rw [dotProduct_single]
    refine Prod.ext (show (0 : InfiniteAdeleRing F) * 0 = 0 from mul_zero _) ?_
    show u i * algebraMap F (FiniteAdeleRing (𝓞 F) F) ((d : F)⁻¹ * s) = _
    rw [map_mul]; ring
  refine ⟨Pi.single i c, fun j => ?_, ?_, fun u hu => ?_⟩
  · by_cases hj : j = i
    · subst hj; rw [Pi.single_eq_same]; exact map_zero (InfiniteAdeleRing.ringEquiv_mixedSpace F)
    · rw [Pi.single_eq_of_ne hj]; exact map_zero (InfiniteAdeleRing.ringEquiv_mixedSpace F)
  · rw [key]; exact hs1
  · rw [key]; exact hs2 _ (hu i)
end GlobalTheory.FinTrig
end
end
section
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
noncomputable section
namespace GlobalTheory.FinTrig
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
local notation "Ô" => GroundTheory.Global.integralFiniteAdeles (𝓞 F) F
theorem int_mem (r : 𝓞 F) : algebraMap F (FiniteAdeleRing (𝓞 F) F) (r : F) ∈ Ô :=
  fun v => GroundTheory.Global.coe_algebraMap_mem_adicCompletionIntegers v r
end GlobalTheory.FinTrig
end
end
section
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
noncomputable section
namespace GlobalTheory.FinTrig
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
local notation "Ô" => GroundTheory.Global.integralFiniteAdeles (𝓞 F) F
theorem lev_of_mul {d e : 𝓞 F} (he : e ≠ 0) {u : κ → FiniteAdeleRing (𝓞 F) F} (h : Lev (d * e) u) :
    Lev d u := fun i => by
  have he' : (e : F) ≠ 0 := by exact_mod_cast he
  have e1 : algebraMap F (FiniteAdeleRing (𝓞 F) F) ((d : F)⁻¹) * u i =
      algebraMap F _ (e : F) * (algebraMap F _ (((d * e : 𝓞 F) : F))⁻¹ * u i) := by
    rw [← mul_assoc, ← map_mul]
    congr 2
    push_cast
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ he', mul_one]
  rw [e1]
  exact mul_mem (int_mem e) (h i)
end GlobalTheory.FinTrig
end
end
section
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
noncomputable section
namespace GlobalTheory.FinTrig
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
local notation "Ô" => GroundTheory.Global.integralFiniteAdeles (𝓞 F) F
theorem good_of_mem {Φ : (κ → AF F) → ℂ} (h : Φ ∈ schA F κ) : Good Φ := by
  induction h using Submodule.span_induction with
  | mem Φ hΦ =>
    obtain ⟨f, g, hg, rfl⟩ := hΦ
    obtain ⟨d, hd, hinv⟩ := inv_level g hg
    refine ⟨d, hd, tsupport g, hg.2, fun x hx => ?_, fun x x' h1 h2 => ?_⟩
    · simp only [pureA]
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    · simp only [pureA]
      have e1 : (fun i => InfiniteAdeleRing.ringEquiv_mixedSpace F (x i).1) =
          fun i => InfiniteAdeleRing.ringEquiv_mixedSpace F (x' i).1 := funext fun i => by rw [h1 i]
      have e2 : (fun i => (x i).2) = (fun i => (x' i).2) + fun i => (x i).2 - (x' i).2 := by
        funext i; simp
      rw [e1, e2, hinv _ _ h2]
  | zero => exact ⟨1, one_ne_zero, ∅, isCompact_empty, fun x _ => rfl, fun _ _ _ _ => rfl⟩
  | add Φ Ψ _ _ hΦ hΨ =>
    obtain ⟨d, hd, T, hT, h0, hi⟩ := hΦ
    obtain ⟨d', hd', T', hT', h0', hi'⟩ := hΨ
    refine ⟨d * d', mul_ne_zero hd hd', T ∪ T', hT.union hT', fun x hx => ?_, fun x x' h1 h2 => ?_⟩
    · simp only [Set.mem_union, not_or] at hx
      simp [h0 x hx.1, h0' x hx.2]
    · have h2' : Lev (d' * d) (fun i => (x i).2 - (x' i).2) := by rw [mul_comm]; exact h2
      simp only [Pi.add_apply]
      rw [hi x x' h1 (lev_of_mul hd' h2), hi' x x' h1 (lev_of_mul hd h2')]
  | smul a Φ _ hΦ =>
    obtain ⟨d, hd, T, hT, h0, hi⟩ := hΦ
    exact ⟨d, hd, T, hT, fun x hx => by simp [h0 x hx], fun x x' h1 h2 => by simp [hi x x' h1 h2]⟩
end GlobalTheory.FinTrig
end
end
section
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
noncomputable section
namespace GlobalTheory.FinTrig
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
local notation "Ô" => GroundTheory.Global.integralFiniteAdeles (𝓞 F) F
theorem loc_chars : ∀ {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (ψ : AddChar (AF F) ℂ), IsStd ψ →
    ∀ Φ ∈ schA F κ, ∀ y : κ → AF F, (∀ z, At (evI F) z → Φ (y + z) = 0) →
    ∃ (s : Finset (κ → AF F)) (c : (κ → AF F) → ℂ), (∀ q ∈ s, ∀ i, evI F (q i) = 0) ∧
      ∑ q ∈ s, c q * ψ (y ⬝ᵥ q) = 1 ∧ ∀ x, (∑ q ∈ s, c q * ψ (x ⬝ᵥ q)) * Φ x = 0 := by
  intro F _ _ κ _ ψ hψ Φ hΦ y hy
  classical
  obtain ⟨d, hd, T, hT, h0, hinv⟩ := good_of_mem hΦ
  set yf : κ → FiniteAdeleRing (𝓞 F) F := fun i => (y i).2 with hyf
  set C := T ∩ {z | Lev d (z - yf)}ᶜ with hCdef
  have hC : IsCompact C := hT.inter_right (isOpen_lev d yf).isClosed_compl
  obtain ⟨t, htC, hcov⟩ := hC.elim_nhds_subcover (fun a => {z | Lev d (z - a)})
    (fun a _ => (isOpen_lev d a).mem_nhds (by simp only [Set.mem_setOf_eq, sub_self]; exact lev_zero d))
  have hsep : ∀ a ∈ C, ∃ q ∈ (Q0 : Set (κ → AF F)), ψ (vecFin (a - yf) ⬝ᵥ q) ≠ 1 ∧
      ∀ u, Lev d u → ψ (vecFin u ⬝ᵥ q) = 1 := fun a ha => exists_sep ψ hψ d (a - yf) ha.2
  choose! q hq0 hq1 hq2 using hsep
  set c : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ := fun a => ψ (vecFin (a - yf) ⬝ᵥ q a) with hc
  set φ : (κ → FiniteAdeleRing (𝓞 F) F) → (κ → AF F) → ℂ := fun a =>
    (1 - c a)⁻¹ • (ψ (-(y ⬝ᵥ q a)) • chi ψ (q a) - c a • 1) with hφ
  have hφx : ∀ a ∈ C, ∀ x, φ a x = (1 - c a)⁻¹ * (ψ (vecFin ((fun i => (x i).2) - yf) ⬝ᵥ q a) - c a) := by
    intro a ha x
    have e1 : ψ (-(y ⬝ᵥ q a)) * ψ (x ⬝ᵥ q a) = ψ (vecFin ((fun i => (x i).2) - yf) ⬝ᵥ q a) := by
      rw [← AddChar.map_add_eq_mul, neg_add_eq_sub, ← sub_dotProduct, dot_eq_vecFin (hq0 a ha)]
      rfl
    simp only [hφ, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, chi, Pi.one_apply, mul_one]
    rw [e1]
  have hφmem : ∀ a ∈ t, φ a ∈ TP ψ := fun a ha =>
    Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (chi_mem ψ (hq0 a (htC a ha))))
      (Submodule.smul_mem _ _ (one_mem_TP ψ)))
  obtain ⟨s, cc, hs, hP⟩ := exists_of_mem_TP ψ (prod_mem_TP ψ t φ hφmem)
  refine ⟨s, cc, hs, ?_, fun x => ?_⟩
  · rw [← hP y, Finset.prod_apply]
    refine Finset.prod_eq_one fun a ha => ?_
    rw [hφx a (htC a ha)]
    have e0 : (fun i => (y i).2) - yf = 0 := sub_self _
    have hne : 1 - c a ≠ 0 := sub_ne_zero.mpr (Ne.symm (hq1 a (htC a ha)))
    rw [e0, vecFin_zero, zero_dotProduct, AddChar.map_zero_eq_one, inv_mul_cancel₀ hne]
  · rw [← hP x, Finset.prod_apply]
    by_cases hxT : (fun i => (x i).2) ∈ T
    · by_cases hL : Lev d ((fun i => (x i).2) - yf)
      · set z : κ → AF F := fun i => (((x i).1 - (y i).1 : InfiniteAdeleRing F), (0 : FiniteAdeleRing (𝓞 F) F)) with hz
        have hzA : At (evI F) z := by
          intro u hu
          have h1 := fst_eq_zero hu
          funext i
          show u * z i = 0
          exact Prod.ext (show u.1 * ((x i).1 - (y i).1) = 0 by rw [h1, zero_mul])
            (show u.2 * (0 : FiniteAdeleRing (𝓞 F) F) = 0 from mul_zero _)
        have e2 : (fun i => (x i).2 - ((y + z) i).2) = (fun i => (x i).2) - yf := by
          funext i
          show (x i).2 - ((y i).2 + 0) = (x i).2 - (y i).2
          rw [add_zero]
        have e3 := hinv x (y + z) (fun i => (add_sub_cancel (y i).1 (x i).1).symm) (by rw [e2]; exact hL)
        rw [e3, hy z hzA, mul_zero]
      · have hxC : (fun i => (x i).2) ∈ C := ⟨hxT, hL⟩
        obtain ⟨a, hat, hxa⟩ := Set.mem_iUnion₂.mp (hcov hxC)
        rw [Finset.prod_eq_zero hat, zero_mul]
        rw [hφx a (htC a hat)]
        have e : (fun i => (x i).2) - yf = ((fun i => (x i).2) - a) + (a - yf) := (sub_add_sub_cancel _ _ _).symm
        rw [e, vecFin_add, add_dotProduct, AddChar.map_add_eq_mul, hq2 a (htC a hat) _ hxa, one_mul, sub_self,
          mul_zero]
    · rw [h0 x hxT, mul_zero]
end GlobalTheory.FinTrig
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
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
set_option maxHeartbeats 1000000
theorem solution : ∀ {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (ψ : AddChar (AF F) ℂ), IsStd ψ →
    ∀ Φ ∈ schA F κ, ∀ y : κ → AF F, (∀ z, At (evI F) z → Φ (y + z) = 0) →
    ∃ (s : Finset (κ → AF F)) (c : (κ → AF F) → ℂ), (∀ q ∈ s, ∀ i, evI F (q i) = 0) ∧
      ∑ q ∈ s, c q * ψ (y ⬝ᵥ q) = 1 ∧ ∀ x, (∑ q ∈ s, c q * ψ (x ⬝ᵥ q)) * Φ x = 0 := by
  first | exact @GlobalTheory.FinTrig.loc_chars | exact GlobalTheory.FinTrig.loc_chars | (intros; apply GlobalTheory.FinTrig.loc_chars <;> assumption)
