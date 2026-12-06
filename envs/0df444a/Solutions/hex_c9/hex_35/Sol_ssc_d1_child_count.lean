-- Prove2me | solution 1 for ssc_d1_child_count
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:03.15407+00:00
-- url     : https://prove2.me/submissions/a9acc92e-075b-4e25-a585-b6299393a574

import Definitions.hex_c5.hex_25.Def_SscModes
import Theorems.hex_6a.hex_e3.Thm_ssc_d1_mode_count


theorem solution {R : Type} [CommSemiring R] {r : ℕ} {b : Fin r → ℕ} {m : Fin r → Fin r → ℕ}
    (P : Ssc.D1.Rows (R := R) b m) (n g p : ℕ) (hg : 0 < g) (hp : 0 < p)
    (tier : ∀ t s, Fin (m t s) → Fin n)
    (multiplicity : ∀ j, (Finset.univ.filter (fun z : Σ t, Ssc.D1.Incoming m t =>
      tier z.1 z.2.1 z.2.2 = j)).card ≤ g) :
    (((Finset.univ.filter (fun β : Ssc.D1.Tuple P =>
      Ssc.D1.tupleWeight (fun t s z => (tier t s z).val+1) β < p)).card : ℕ) : ℝ) ≤
      Real.exp ((1 + ∑' h : ℕ, 1/((h:ℝ)+1)^2) * Real.sqrt ((g:ℝ)*p)) := by
  classical
  let slots := Σ t, Ssc.D1.Incoming m t
  let level := fun z : slots => tier z.1 z.2.1 z.2.2
  let w := fun t s z => (tier t s z).val+1
  let good := Finset.univ.filter (fun β : Ssc.D1.Tuple P => Ssc.D1.tupleWeight w β < p)
  let exponent := fun (β : Ssc.D1.Tuple P) (z : slots) => (β z.1).val z.2
  have total (β : Ssc.D1.Tuple P) :
      Finset.univ.sum (fun z : slots => ((level z).val+1)*exponent β z) = Ssc.D1.tupleWeight w β := by
    dsimp only [slots, level, exponent]
    rw [Fintype.sum_sigma]
    simp_rw [Fintype.sum_sigma]
    unfold Ssc.D1.tupleWeight Ssc.D1.sourceWeight
    exact Finset.sum_comm
  have cap (β : ↥good) (z : slots) : exponent β.val z < p := by
    have upper : Ssc.D1.tupleWeight w β.val < p := (Finset.mem_filter.mp β.property).2
    refine lt_of_le_of_lt ?_ upper
    rw [← total]
    calc
      _ ≤ ((level z).val+1)*exponent β.val z := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      _ ≤ _ := Finset.single_le_sum (f := fun z : slots => ((level z).val+1)*exponent β.val z)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)
  let code := fun (β : ↥good) (z : slots) => (⟨exponent β.val z, (cap β z).trans (Nat.lt_succ_self _)⟩ : Fin (p+1))
  have injective : Function.Injective code := by
    intro x y eq
    apply Subtype.ext
    funext t
    apply Subtype.ext
    ext z
    exact congrArg Fin.val (congrFun eq ⟨t,z⟩)
  let images := Finset.univ.image code
  have card : images.card = good.card := by
    dsimp only [images]
    rw [Finset.card_image_of_injective _ injective]
    simp
  change (good.card : ℝ) ≤ _
  rw [← card]
  apply ssc_d1_mode_count n g p hg hp level images multiplicity
  intro x hx
  obtain ⟨β,_,rfl⟩ := Finset.mem_image.mp hx
  change Finset.univ.sum (fun z : slots => ((level z).val+1)*exponent β.val z) ≤ p
  rw [total]
  exact le_of_lt ((Finset.mem_filter.mp β.property).2)
