-- Prove2me | solution 1 for GlobalTheory.SymLevelDatum.locSmall_phiGS
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:21:52.167987+00:00
-- url     : https://prove2.me/submissions/46eceaaa-eb6f-46a9-b6e5-01e5cbb19b94

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_35.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOne
import Definitions.hex_c4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricLevelTypePrimeDatumLocallySmall
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_2f.hex_b3.Thm_GlobalTheory_SymLevelDatum_entB_add_smul
import Theorems.hex_56.hex_01.Thm_GlobalTheory_SymLevelDatum_intAt_add_iff
import Theorems.hex_1f.hex_35.Thm_GlobalTheory_SymLevelDatum_intAt_natCast
import Theorems.hex_f9.hex_ce.Thm_GlobalTheory_SymLevelDatum_lamGvS_congr
import Theorems.hex_1d.hex_17.Thm_GlobalTheory_SymLevelDatum_maps_lamY_iff
import Theorems.hex_d2.hex_76.Thm_GlobalTheory_SymLevelDatum_norm_addChar
import Theorems.hex_ef.hex_4d.Thm_GlobalTheory_SymLevelDatum_norm_unitV
import Theorems.hex_1c.hex_34.Thm_GlobalTheory_SymLevelDatum_redP_add_mul
import Theorems.hex_fb.hex_c3.Thm_GlobalTheory_SymLevelDatum_unitV_det_congr
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
open GlobalTheory
open GlobalTheory.SymLevelDatum
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE GlobalTheory.RowTypeInv
theorem solution (E K : Type) [Field E] [NumberField E] [StarRing E] [Field K] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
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
