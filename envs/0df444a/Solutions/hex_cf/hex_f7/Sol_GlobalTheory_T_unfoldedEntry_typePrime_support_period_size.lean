-- Prove2me | solution 1 for GlobalTheory.T.unfoldedEntry_typePrime_support_period_size
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:42:09.153994+00:00
-- url     : https://prove2.me/submissions/9baf09cf-dc09-40ba-953d-49a1f512d8f3

import Mathlib
import Definitions.hex_0c.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldedEntryTypePrimeSupportPeriodSize
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ColHeightSharpWith
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_35.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldedEntryTypePrimeSupportPeriodSizeStatement
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_1e.hex_fe.Thm_Formalism_L2_Col_reduction_eq_zero_of_not_integral
import Theorems.hex_5b.hex_3f.Thm_GlobalTheory_ColNorms_MovedDatum_locSmall_om
import Theorems.hex_91.hex_d8.Thm_GlobalTheory_ColNorms_Unfold_norm_volN_inv_le
import Theorems.hex_09.hex_ed.Thm_GlobalTheory_ColNorms_Unfold_rank_le
import Theorems.hex_94.hex_c2.Thm_GlobalTheory_ColNorms_Unfold_relIndex_le
import Theorems.hex_ba.hex_31.Thm_GlobalTheory_ColNorms_Unfold_unfolding_smallHomFunction_levelPrime_bounded
import Theorems.hex_1f.hex_34.Thm_GlobalTheory_Core_Ht2_BadPrimesS_bad_primes_sharp
import Theorems.hex_13.hex_85.Thm_GlobalTheory_GO_ChRoot_psi_root
import Theorems.hex_2f.hex_b3.Thm_GlobalTheory_SymLevelDatum_entB_add_smul
import Theorems.hex_56.hex_01.Thm_GlobalTheory_SymLevelDatum_intAt_add_iff
import Theorems.hex_1f.hex_35.Thm_GlobalTheory_SymLevelDatum_intAt_natCast
import Theorems.hex_1d.hex_17.Thm_GlobalTheory_SymLevelDatum_maps_lamY_iff
import Theorems.hex_d2.hex_76.Thm_GlobalTheory_SymLevelDatum_norm_addChar
import Theorems.hex_ef.hex_4d.Thm_GlobalTheory_SymLevelDatum_norm_unitV
import Theorems.hex_fb.hex_c3.Thm_GlobalTheory_SymLevelDatum_unitV_det_congr
import Theorems.hex_ba.hex_ab.Thm_P2M_GlobalTheory_SymLevelDatum_intAt_sum__82d10012e115
import Theorems.hex_df.hex_17.Thm_P2M_GlobalTheory_SymLevelDatum_redP_sum__8e1f749da15e
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
namespace GlobalTheory
namespace SymLevelDatum
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE GlobalTheory.RowTypeInv
section
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
variable {K : Type} [Field K]
omit [StarRing E]
theorem lamGvS_congr (ψ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) {k r t j : ℕ} (hk : k ≤ r)
    {M M' : ℕ → ℕ → E} (hM : ∀ p p', p < r + j * t → p' < r + j * t → IntAt P (M p p'))
    (hM' : ∀ p p', p < r + j * t → p' < r + j * t → IntAt P (M' p p'))
    (h : ∀ p p', p < r + j * t → p' < r + j * t → redP P (M p p') = redP P (M' p p')) :
    lamGvS ψ χ k r t j M = lamGvS ψ χ k r t j M' := by
  unfold lamGvS
  have key : ∀ A : ℕ → ℕ → E, (∀ p p', p < r + j * t → p' < r + j * t → IntAt P (A p p')) →
      redP P (∑ i ∈ Finset.range (k - 1), A i (i + 1) + ∑ i ∈ Finset.range (r - k - 1), A (k + i) (k + i + 1)) =
        ∑ i ∈ Finset.range (k - 1), redP P (A i (i + 1)) +
          ∑ i ∈ Finset.range (r - k - 1), redP P (A (k + i) (k + i + 1)) := by
    intro A hA
    have h1 : ∀ i ∈ Finset.range (k - 1), IntAt P (A i (i + 1)) := fun i hi => by
      rw [Finset.mem_range] at hi
      exact hA _ _ (by omega) (by omega)
    have h2 : ∀ i ∈ Finset.range (r - k - 1), IntAt P (A (k + i) (k + i + 1)) := fun i hi => by
      rw [Finset.mem_range] at hi
      exact hA _ _ (by omega) (by omega)
    rw [reduction_add (intAt_sum' P _ _ h1) (intAt_sum' P _ _ h2), redP_sum' P _ _ h1, redP_sum' P _ _ h2]
  congr 1
  · rw [key M hM, key M' hM']
    congr 2
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      exact h _ _ (by omega) (by omega)
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      exact h _ _ (by omega) (by omega)
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hb : ∀ s : Fin t, r + i * t + s.1 < r + j * t := fun s => by
      have h1 := s.2
      have h2 : (i + 1) * t ≤ j * t := Nat.mul_le_mul_right t hi
      rw [Nat.add_mul, one_mul] at h2
      omega
    exact unitV_det_congr P _ (fun s s' => hM _ _ (hb s) (hb s')) (fun s s' => hM' _ _ (hb s) (hb s'))
      (fun s s' => h _ _ (hb s) (hb s'))
end
end SymLevelDatum
end GlobalTheory
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
namespace GlobalTheory
namespace SymLevelDatum
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE GlobalTheory.RowTypeInv
section
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
omit [StarRing E]
theorem redP_add_mul (hP : (q : 𝓞 E) ∈ P.asIdeal) (a : E) {b : E} (hb : IntAt P b) :
    redP P (a + q * b) = redP P a := by
  have hqb := (intAt_natCast P q).mul hb
  by_cases ha : IntAt P a
  · have : redP P (q : E) = 0 := by
      have := reduction_coe P (q : 𝓞 E)
      rw [map_natCast (algebraMap (𝓞 E) E)] at this
      rw [this, Ideal.Quotient.eq_zero_iff_mem.2 hP]
    rw [reduction_add ha hqb, reduction_mul (intAt_natCast P q) hb, this, zero_mul, add_zero]
  · rw [reduction_eq_zero_of_not_integral P ha, reduction_eq_zero_of_not_integral P (by rwa [intAt_add_iff P hqb])]
end
end SymLevelDatum
end GlobalTheory
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
namespace GlobalTheory
namespace SymLevelDatum
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE GlobalTheory.RowTypeInv
theorem locSmall_phiGS (E K : Type) [Field E] [NumberField E] [StarRing E] [Field K] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
    (ψ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (k rS r t j c' n' c n : ℕ) (hq : q ≠ 0)
    (hP : (q : 𝓞 E) ∈ P.asIdeal) (ha : n' + c' = r + (j - 1) * t) (hle : n' + c' ≤ n + c) (hk' : k ≤ n') (hk : k ≤ n)
    (hr : k ≤ r) :
    LocSmall q (LocE.lamY P q n' c' fun i => i + 1) (LocE.lamY P q n c fun i => i + 1)
      (LocE.PhiGS q ψ χ k rS r t j c' n' c n) 1 := by
  have hq' : (q : E) ≠ 0 := Nat.cast_ne_zero.2 hq
  refine ⟨fun x hx => ?_, fun x z hz => ?_, fun σ x => ?_⟩
  · rw [maps_lamY_iff P q hq hk' hk]
    unfold PhiGS at hx
    simp only at hx
    split_ifs at hx with h
    · intro p p' hp hp'
      exact h.1 p p' hp (ha ▸ hp')
    · exact absurd rfl hx
  · rw [maps_lamY_iff P q hq hk' hk] at hz
    unfold PhiGS
    have e := entB_add_smul q k c' n' c n (fun i => i + 1) (fun i => i + 1) x z (q : E)
    generalize entB q k c' n' c n (fun i => i + 1) (fun i => i + 1) (x + (q : E) • z) = M' at e
    generalize entB q k c' n' c n (fun i => i + 1) (fun i => i + 1) x = M at e
    generalize entB q k c' n' c n (fun i => i + 1) (fun i => i + 1) z = Z at e hz
    rw [ha] at hz hle
    have hI : ∀ p p', p < n + c → p' < r + (j - 1) * t → (IntAt P (M' p p') ↔ IntAt P (M p p')) := fun p p' hp hp' => by
      rw [e, intAt_add_iff P ((intAt_natCast P q).mul (hz p p' hp hp'))]
    have hD : ∀ p p', p < n + c → p' < r + (j - 1) * t → (IntAt P (M' p p' / q) ↔ IntAt P (M p p' / q)) :=
      fun p p' hp hp' => by
        rw [e, add_div, mul_div_cancel_left₀ _ hq', intAt_add_iff P (hz p p' hp hp')]
    have hR : ∀ p p', p < r + (j - 1) * t → p' < r + (j - 1) * t → redP P (M' p p') = redP P (M p p') :=
      fun p p' hp hp' => by
        rw [e, redP_add_mul P q hP _ (hz p p' (by omega) hp')]
    simp only
    refine @if_ctx_congr _ _ _ (_) (_) _ _ _ _ ?_ (fun h => ?_) (fun _ => rfl)
    · refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
      · exact forall₂_congr fun p p' => forall₂_congr fun hp hp' => hI p p' hp hp'
      · exact forall₂_congr fun p p' => forall₃_congr fun _ hp hp' => hD p p' hp hp'
      · refine forall₂_congr fun p' hp' => and_congr ?_ (forall₄_congr fun p hp _ _ => ?_)
        · rw [hR _ _ (by omega) (by omega)]
        · rw [hR _ _ hp (by omega)]
      · refine forall₂_congr fun p p' => forall₄_congr fun _ hp' hp _ => ?_
        rw [hR _ _ hp hp']
    · have hM : ∀ p p', p < r + (j - 1) * t → p' < r + (j - 1) * t → IntAt P (M p p') :=
        fun p p' hp hp' => h.1 p p' (by omega) hp'
      have hM' : ∀ p p', p < r + (j - 1) * t → p' < r + (j - 1) * t → IntAt P (M' p p') :=
        fun p p' hp hp' => (hI p p' (by omega) hp').2 (hM p p' hp hp')
      rw [lamGvS_congr P ψ χ hr hM' hM hR]
      congr 2
      exact unitV_det_congr P _ (fun s s' => hM' _ _ s.2 s'.2) (fun s s' => hM _ _ s.2 s'.2)
        (fun s s' => hR _ _ s.2 s'.2)
  · unfold PhiGS
    simp only
    split_ifs
    · unfold lamGvS
      rw [map_mul, map_mul, norm_mul, norm_mul, norm_addChar, one_mul, map_inv₀, norm_inv, map_prod, norm_prod]
      refine mul_le_one₀ (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => ?_) (by positivity) ?_
      · rcases norm_unitV P σ (χ i) _ with h | h <;> rw [h] <;> norm_num
      · rcases norm_unitV P σ (χ (j - 1)) _ with h | h <;> rw [h] <;> norm_num
    · simp
end SymLevelDatum
end GlobalTheory
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.symmetricLevel_typePrime_datum_locally_small : ∀ (E K : Type) [Field E] [NumberField E] [StarRing E] [Field K] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (ψ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (k rS r t j c' n' c n : ℕ), q ≠ 0 → (q : 𝓞 E) ∈ P.asIdeal → n' + c' = r + (j - 1) * t → n' + c' ≤ n + c → k ≤ n' → k ≤ n → k ≤ r → LocSmall q (LocE.lamY P q n' c' fun i => i + 1) (LocE.lamY P q n c fun i => i + 1) (LocE.PhiGS q ψ χ k rS r t j c' n' c n) 1 := by
  first | exact @GlobalTheory.SymLevelDatum.locSmall_phiGS | exact GlobalTheory.SymLevelDatum.locSmall_phiGS | (intros; apply GlobalTheory.SymLevelDatum.locSmall_phiGS <;> assumption)
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms GlobalTheory.CoreHt GlobalTheory.Core.Ht2
open scoped ComplexOrder
namespace GlobalTheory.Core.Ht2.MovedDatumS
theorem omPhi_locSmall_sharp : ∀ (CY : ℝ) (D : D7) (N : NumDatum) (X : Fields) (s : Seam D X) (Pr : Primes X) (W : Wts X Pr.Word N.R) (Ch : Chars X Pr N.R.m) (G : ChGlob X N.R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (Sg : Set ℕ) (mu : Tup X.F X.E X.K Sg) (cst : LocCst X (rowSG Pr sel mu)) (I : ChIdx X Pr N.R (QE sel (mu : Chr X.F X.E X.K))) (dl : ℂ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) (pl : RPl N.R ≃ X.Tau) (u : Pr.Word) (δ : Code N), HypS CY N s W Ch G sel mu cst I dl χ cD pl u δ → ∀ i, i + 1 < N.R.m → ∀ (P : rowSG Pr sel mu) (h : AutY X N.R i) (h' : AutY X N.R (i + 1)), h ∈ stabL X.E _ (lamYat (Pr := Pr) i P.1) → h' ∈ stabL X.E _ (lamYat (Pr := Pr) (i + 1) P.1) → LocSmall (Formalism.L2.Col.qOf P.1) (lamYat (Pr := Pr) (R := N.R) i P.1) (lamYat (Pr := Pr) (R := N.R) (i + 1) P.1) (omPhi Ch sel mu cst i P h h') 1 := by
  intro CY D N X s Pr W Ch G sel Sg mu cst I dl χ cD pl u δ H i hi P h h' hh hh'
  have hP : P.1 ∈ Pr.vGs :=
    (GlobalTheory.Core.Ht2.BadPrimesS.bad_primes_sharp CY D N X s Pr W Ch G sel Sg mu cst I dl χ cD pl u δ H).1 P.1 P.2
  have hs : cst.sharp = true := H.2.2.2.2.2.1
  unfold omPhi muAt
  unfold lamYat LocE.lamY at hh hh' ⊢
  refine GlobalTheory.ColNorms.MovedDatum.locSmall_om _ _ _ hh hh' ?_
  unfold PhiAt
  rw [hs]
  simp only [if_pos hP, if_true]
  have hq0 : Formalism.L2.Col.qOf P.1 ≠ 0 := fun h0 => P.1.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
  have hN : ∀ j, N.R.N j = N.R.k + j * N.R.t + j := fun j => by unfold Ranks.N; ring
  have h2 := N.R.two_le_m
  refine GlobalTheory.T.symmetricLevel_typePrime_datum_locally_small X.E X.K P.1 _ _ _ _ _ _ _ (i + 1) _ _ _ _ hq0 (Ideal.absNorm_mem _) ?_ ?_ ?_ ?_ ?_
  · rw [hN, Nat.add_sub_cancel]; unfold Formalism.L2.Col.cOf Ranks.r; omega
  · rw [hN, hN, add_mul]; unfold Formalism.L2.Col.cOf; omega
  · rw [hN]; omega
  · rw [hN]; omega
  · unfold Ranks.r; omega
end GlobalTheory.Core.Ht2.MovedDatumS
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms GlobalTheory.CoreHt GlobalTheory.Core.Ht2
open scoped ComplexOrder
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.movedDatum_small_typePrime_any_level : ∀ (CY : ℝ) (D : D7) (N : NumDatum) (X : Fields) (s : Seam D X) (Pr : Primes X) (W : Wts X Pr.Word N.R) (Ch : Chars X Pr N.R.m) (G : ChGlob X N.R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (Sg : Set ℕ) (mu : Tup X.F X.E X.K Sg) (cst : LocCst X (rowSG Pr sel mu)) (I : ChIdx X Pr N.R (QE sel (mu : Chr X.F X.E X.K))) (dl : ℂ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) (pl : RPl N.R ≃ X.Tau) (u : Pr.Word) (δ : Code N), HypS CY N s W Ch G sel mu cst I dl χ cD pl u δ → ∀ i, i + 1 < N.R.m → ∀ (P : rowSG Pr sel mu) (h : AutY X N.R i) (h' : AutY X N.R (i + 1)), h ∈ stabL X.E _ (lamYat (Pr := Pr) i P.1) → h' ∈ stabL X.E _ (lamYat (Pr := Pr) (i + 1) P.1) → LocSmall (Formalism.L2.Col.qOf P.1) (lamYat (Pr := Pr) (R := N.R) i P.1) (lamYat (Pr := Pr) (R := N.R) (i + 1) P.1) (omPhi Ch sel mu cst i P h h') 1 := by
  first | exact @GlobalTheory.Core.Ht2.MovedDatumS.omPhi_locSmall_sharp | exact GlobalTheory.Core.Ht2.MovedDatumS.omPhi_locSmall_sharp | (intros; apply GlobalTheory.Core.Ht2.MovedDatumS.omPhi_locSmall_sharp <;> assumption)
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms GlobalTheory.CoreHt GlobalTheory.Core.Ht2
open scoped ComplexOrder
namespace GlobalTheory.Core.Ht2.UnfoldS
open GlobalTheory.TopStep GlobalTheory.LastSteps GlobalTheory.PadicUnfold GlobalTheory.PadicUnfold.Period GlobalTheory.ColNorms.Unfold
theorem locSmall_XiAt_sharp : ∃ C : ℕ, ∀ (CY : ℝ) (D : D7) (N : NumDatum) (X : Fields) (s : Seam D X) (Pr : Primes X) (W : Wts X Pr.Word N.R) (Ch : Chars X Pr N.R.m) (G : ChGlob X N.R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (Sg : Set ℕ) (mu : Tup X.F X.E X.K Sg) (cst : LocCst X (rowSG Pr sel mu)) (I : ChIdx X Pr N.R (QE sel (mu : Chr X.F X.E X.K))) (dl : ℂ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) (pl : RPl N.R ≃ X.Tau) (u : Pr.Word) (δ : Code N), HypS CY N s W Ch G sel mu cst I dl χ cD pl u δ → ∀ i, i + 2 < N.R.m → ∀ (al : I.β i) (be : I.β (i + 1)) (P : rowSG Pr sel mu), LocSmall (Formalism.L2.Col.qOf P.1) (stdAt X.E (N.R.N i) P.1) (stdAt X.E (N.R.N (i + 1)) P.1) (XiAt Ch sel mu cst i P (I.h i al P) (I.h (i + 1) be P)) ((Formalism.L2.Col.qOf P.1 : ℝ) ^ (C * N.R.m ^ 2 * N.Nm ^ 2)) := by
  refine ⟨2, fun CY D N X s Pr W Ch G sel Sg mu cst I dl χ cD pl u δ H i hi al be P => ?_⟩
  obtain ⟨hvG, hpr, -⟩ := GlobalTheory.Core.Ht2.BadPrimesS.bad_primes_sharp CY D N X s Pr W Ch G sel Sg mu cst I dl χ cD pl u δ H
  have hP : P.1 ∈ Pr.vGs := hvG _ P.2
  obtain ⟨g, -, hg, -, hg2, -⟩ := hpr _ hP
  have hom := GlobalTheory.T.movedDatum_small_typePrime_any_level CY D N X s Pr W Ch G sel Sg mu cst I dl χ cD pl u δ H i (by omega) P (I.h i al P) (I.h (i + 1) be P)
  obtain ⟨hH, -, -, -, -, hsharp, hI, -⟩ := H
  have hPr : Pr.Ok := hH.2.2.2.2.2.2.2.2.2.1
  have hq : (Formalism.L2.Col.qOf P.1).Prime := hg ▸ hPr.g_prime g
  rw [← hg] at hg2
  have hs' := hI.stabG (i + 1) be P hP
  replace hom := hom (hI.stabG i al P hP) hs'
  unfold lamYat at hom hs'
  rw [if_pos hP] at hom hs'
  have hE := unfolding_smallHomFunction_levelPrime_bounded hq (c' := cOf N.R i) (c := cOf N.R (i + 1)) (by unfold cOf; omega) cst.A cst.B (cst.psi P)
    (fun a ha => by
      have := GlobalTheory.GO.ChRoot.psi_root hI.cst_ok P a (by rwa [hI.depthG P hP, pow_one])
      rwa [hI.depthG P hP, pow_one] at this) _ hom
  refine ⟨fun x hx => hE.1 x (right_ne_zero_of_mul hx), fun x z hz => ?_, fun σ x => ?_⟩
  · unfold XiAt E1at
    rw [hE.2.1 x z hz]
  · have hq1 : (1 : ℝ) ≤ Formalism.L2.Col.qOf P.1 := by exact_mod_cast hq.one_le
    unfold XiAt E1at
    rw [map_mul, norm_mul]
    have h1 := (norm_volN_inv_le (K := X.K) _ _ σ).trans (Nat.cast_le.2
      (relIndex_le hg2 N.R.k N.R.rS N.R.r N.R.t (N.R.N (i + 1)) (cOf N.R (i + 1)) _ hs'))
    unfold Jat lamYat
    rw [if_pos hP, if_pos hP, if_pos hsharp]
    refine (mul_le_mul h1 (hE.2.2 σ x) (norm_nonneg _) (Nat.cast_nonneg _)).trans ?_
    rw [Nat.cast_pow, ← pow_add]
    refine pow_le_pow_right₀ hq1 ?_
    have a1 := rank_le N.R (j := i) (by omega)
    have a2 := rank_le N.R (j := i + 1) (by omega)
    have a3 : cOf N.R i + 1 ≤ N.R.m := by unfold cOf; omega
    unfold NumDatum.Nm
    generalize N.R.N i + cOf N.R i = a at a1 ⊢
    generalize N.R.N (i + 1) + cOf N.R (i + 1) = b at a2 ⊢
    generalize N.R.N N.R.m = M at a1 a2 ⊢
    have b1 : b * b ≤ M * M := Nat.mul_le_mul a2 a2
    have b2 : b * a ≤ M * M := Nat.mul_le_mul a2 a1
    calc b * b + cOf N.R i * (b * a) ≤ M * M + cOf N.R i * (M * M) := by gcongr
      _ = (cOf N.R i + 1) * M ^ 2 := by ring
      _ ≤ (2 * N.R.m ^ 2) * M ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
end GlobalTheory.Core.Ht2.UnfoldS
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms GlobalTheory.CoreHt GlobalTheory.Core.Ht2
open scoped ComplexOrder
set_option maxHeartbeats 1000000
theorem solution : ∃ C : ℕ, ∀ (CY : ℝ) (D : D7) (N : NumDatum) (X : Fields) (s : Seam D X) (Pr : Primes X) (W : Wts X Pr.Word N.R) (Ch : Chars X Pr N.R.m) (G : ChGlob X N.R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (Sg : Set ℕ) (mu : Tup X.F X.E X.K Sg) (cst : LocCst X (rowSG Pr sel mu)) (I : ChIdx X Pr N.R (QE sel (mu : Chr X.F X.E X.K))) (dl : ℂ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) (pl : RPl N.R ≃ X.Tau) (u : Pr.Word) (δ : Code N), HypS CY N s W Ch G sel mu cst I dl χ cD pl u δ → ∀ i, i + 2 < N.R.m → ∀ (al : I.β i) (be : I.β (i + 1)) (P : rowSG Pr sel mu), LocSmall (Formalism.L2.Col.qOf P.1) (stdAt X.E (N.R.N i) P.1) (stdAt X.E (N.R.N (i + 1)) P.1) (XiAt Ch sel mu cst i P (I.h i al P) (I.h (i + 1) be P)) ((Formalism.L2.Col.qOf P.1 : ℝ) ^ (C * N.R.m ^ 2 * N.Nm ^ 2)) := by
  first | exact @GlobalTheory.Core.Ht2.UnfoldS.locSmall_XiAt_sharp | exact GlobalTheory.Core.Ht2.UnfoldS.locSmall_XiAt_sharp | (intros; apply GlobalTheory.Core.Ht2.UnfoldS.locSmall_XiAt_sharp <;> assumption)
