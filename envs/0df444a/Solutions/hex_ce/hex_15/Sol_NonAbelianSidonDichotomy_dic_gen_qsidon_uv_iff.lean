-- Prove2me | solution 1 for NonAbelianSidonDichotomy.dic_gen_qsidon_uv_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:47:24.475478+00:00
-- url     : https://prove2.me/submissions/27735ec0-7a02-4b86-9d10-756c9dcffe5c

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3
import Theorems.hex_13.hex_15.Thm_NonAbelianSidonDichotomy_mul_right_cancel

open NonAbelianSidonDichotomy

theorem solution {H : Type} (Hops : AbGroupOps H) (z : H)
    (hz2 : Hops.mul z z = Hops.one) (U V : H → Prop) :
    IsLSidon (dicGenOps Hops z hz2) (fun p => if p.2 then V p.1 else U p.1) ↔
      (IsLSidon Hops.toGroupOps U ∧
       IsLSidon Hops.toGroupOps V ∧
       (∀ u1 u2 v1 v2 : H, U u1 → U u2 → V v1 → V v2 → u1 ≠ u2 → v1 ≠ v2 →
          Hops.mul u1 (Hops.inv u2) ≠ Hops.mul v1 (Hops.inv v2)) ∧
       (∀ u1 u2 v1 v2 : H, U u1 → U u2 → V v1 → V v2 →
          Hops.mul u1 v1 = Hops.mul u2 v2 → u1 = u2 ∧ v1 = v2) ∧
       (∀ u1 u2 v1 v2 : H, U u1 → U u2 → V v1 → V v2 →
          Hops.mul u1 v1 ≠ Hops.mul (Hops.mul u2 v2) z)) := by
  have hzinv : Hops.inv z = z := (inv_unique Hops.toGroupOps hz2).symm
  have hFF : ∀ u1 u2 : H,
      (dicGenOps Hops z hz2).mul (u1, false) ((dicGenOps Hops z hz2).inv (u2, false)) =
      (Hops.mul u1 (Hops.inv u2), false) := fun u1 u2 => rfl
  have hTT : ∀ v1 v2 : H,
      (dicGenOps Hops z hz2).mul (v1, true) ((dicGenOps Hops z hz2).inv (v2, true)) =
      (Hops.mul v1 (Hops.inv v2), false) := by
    intro v1 v2
    simp only [dicGenOps, Bool.not_true, Bool.false_eq_true, ↓reduceIte, inv_mul_rev Hops.toGroupOps, hzinv]
    apply Prod.ext
    · calc Hops.mul (Hops.mul v1 (Hops.mul z (Hops.inv v2))) z
          = Hops.mul (Hops.mul v1 (Hops.inv v2)) (Hops.mul z z) := by
              rw [Hops.mul_comm z (Hops.inv v2), ← Hops.mul_assoc v1 (Hops.inv v2) z, Hops.mul_assoc]
        _ = Hops.mul v1 (Hops.inv v2) := by rw [hz2, Hops.mul_one]
    · rfl
  have hTF : ∀ v u : H,
      (dicGenOps Hops z hz2).mul (v, true) ((dicGenOps Hops z hz2).inv (u, false)) =
      (Hops.mul u v, true) := by
    intro v u
    simp only [dicGenOps, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, inv_inv_eq Hops.toGroupOps]
    exact congrArg (·, true) (Hops.mul_comm v u)
  have hFT : ∀ u v : H,
      (dicGenOps Hops z hz2).mul (u, false) ((dicGenOps Hops z hz2).inv (v, true)) =
      (Hops.mul (Hops.mul u v) z, true) := by
    intro u v
    simp only [dicGenOps, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Hops.mul_assoc]
  constructor
  · intro hQ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b c d ha hb hc hd hab hcd heq
      have h1 : (dicGenOps Hops z hz2).mul (a, false) ((dicGenOps Hops z hz2).inv (b, false)) =
                (dicGenOps Hops z hz2).mul (c, false) ((dicGenOps Hops z hz2).inv (d, false)) := by
        rw [hFF, hFF, heq]
      have hres := hQ (a, false) (b, false) (c, false) (d, false) ha hb hc hd
        (fun h => hab (congrArg Prod.fst h)) (fun h => hcd (congrArg Prod.fst h)) h1
      exact ⟨congrArg Prod.fst hres.1, congrArg Prod.fst hres.2⟩
    · intro a b c d ha hb hc hd hab hcd heq
      have h1 : (dicGenOps Hops z hz2).mul (a, true) ((dicGenOps Hops z hz2).inv (b, true)) =
                (dicGenOps Hops z hz2).mul (c, true) ((dicGenOps Hops z hz2).inv (d, true)) := by
        rw [hTT, hTT, heq]
      have hres := hQ (a, true) (b, true) (c, true) (d, true) ha hb hc hd
        (fun h => hab (congrArg Prod.fst h)) (fun h => hcd (congrArg Prod.fst h)) h1
      exact ⟨congrArg Prod.fst hres.1, congrArg Prod.fst hres.2⟩
    · intro u1 u2 v1 v2 hu1 hu2 hv1 hv2 hu hv heq
      have h1 : (dicGenOps Hops z hz2).mul (u1, false) ((dicGenOps Hops z hz2).inv (u2, false)) =
                (dicGenOps Hops z hz2).mul (v1, true) ((dicGenOps Hops z hz2).inv (v2, true)) := by
        rw [hFF, hTT, heq]
      have hres := hQ (u1, false) (u2, false) (v1, true) (v2, true) hu1 hu2 hv1 hv2
        (fun h => hu (congrArg Prod.fst h)) (fun h => hv (congrArg Prod.fst h)) h1
      cases hres.1
    · intro u1 u2 v1 v2 hu1 hu2 hv1 hv2 heq
      have h1 : (dicGenOps Hops z hz2).mul (v1, true) ((dicGenOps Hops z hz2).inv (u1, false)) =
                (dicGenOps Hops z hz2).mul (v2, true) ((dicGenOps Hops z hz2).inv (u2, false)) := by
        rw [hTF, hTF, heq]
      have hres := hQ (v1, true) (u1, false) (v2, true) (u2, false) hv1 hu1 hv2 hu2
        (by intro h; cases h) (by intro h; cases h) h1
      exact ⟨congrArg Prod.fst hres.2, congrArg Prod.fst hres.1⟩
    · intro u1 u2 v1 v2 hu1 hu2 hv1 hv2 heq
      have h1 : (dicGenOps Hops z hz2).mul (v1, true) ((dicGenOps Hops z hz2).inv (u1, false)) =
                (dicGenOps Hops z hz2).mul (u2, false) ((dicGenOps Hops z hz2).inv (v2, true)) := by
        rw [hTF, hFT, heq]
      have hres := hQ (v1, true) (u1, false) (u2, false) (v2, true) hv1 hu1 hu2 hv2
        (by intro h; cases h) (by intro h; cases h) h1
      cases hres.1
  · rintro ⟨hU, hV, hdisj, hsum_inj, hsum_shift⟩ ⟨a, ba⟩ ⟨b, bb⟩ ⟨c, bc⟩ ⟨d, bd⟩ ha hb hc hd hab hcd heq
    cases ba <;> cases bb <;> cases bc <;> cases bd
    · rw [hFF, hFF] at heq
      have hres := hU a b c d ha hb hc hd
        (fun h => hab (by subst h; rfl)) (fun h => hcd (by subst h; rfl)) (congrArg Prod.fst heq)
      exact ⟨by rw [hres.1], by rw [hres.2]⟩
    · rw [hFF, hFT] at heq; have hs := congrArg Prod.snd heq; cases hs
    · rw [hFF, hTF] at heq; have hs := congrArg Prod.snd heq; cases hs
    · rw [hFF, hTT] at heq
      exact False.elim (hdisj a b c d ha hb hc hd
        (fun h => hab (by subst h; rfl)) (fun h => hcd (by subst h; rfl)) (congrArg Prod.fst heq))
    · rw [hFT, hFF] at heq; have hs := congrArg Prod.snd heq; cases hs
    · rw [hFT, hFT] at heq
      have h1 : Hops.mul a b = Hops.mul c d := mul_right_cancel Hops.toGroupOps (congrArg Prod.fst heq)
      have hres := hsum_inj a c b d ha hc hb hd h1
      exact ⟨by rw [hres.1], by rw [hres.2]⟩
    · rw [hFT, hTF] at heq
      exact False.elim (hsum_shift d a c b hd ha hc hb (congrArg Prod.fst heq).symm)
    · rw [hFT, hTT] at heq; have hs := congrArg Prod.snd heq; cases hs
    · rw [hTF, hFF] at heq; have hs := congrArg Prod.snd heq; cases hs
    · rw [hTF, hFT] at heq
      exact False.elim (hsum_shift b c a d hb hc ha hd (congrArg Prod.fst heq))
    · rw [hTF, hTF] at heq
      have hres := hsum_inj b d a c hb hd ha hc (congrArg Prod.fst heq)
      exact ⟨by rw [hres.2], by rw [hres.1]⟩
    · rw [hTF, hTT] at heq; have hs := congrArg Prod.snd heq; cases hs
    · rw [hTT, hFF] at heq
      exact False.elim (hdisj c d a b hc hd ha hb
        (fun h => hcd (by subst h; rfl)) (fun h => hab (by subst h; rfl)) (congrArg Prod.fst heq).symm)
    · rw [hTT, hFT] at heq; have hs := congrArg Prod.snd heq; cases hs
    · rw [hTT, hTF] at heq; have hs := congrArg Prod.snd heq; cases hs
    · rw [hTT, hTT] at heq
      have hres := hV a b c d ha hb hc hd
        (fun h => hab (by subst h; rfl)) (fun h => hcd (by subst h; rfl)) (congrArg Prod.fst heq)
      exact ⟨by rw [hres.1], by rw [hres.2]⟩
