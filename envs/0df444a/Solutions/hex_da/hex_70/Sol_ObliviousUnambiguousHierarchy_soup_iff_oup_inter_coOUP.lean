-- Prove2me | solution 1 for ObliviousUnambiguousHierarchy.soup_iff_oup_inter_coOUP
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:38:51.713611+00:00
-- url     : https://prove2.me/submissions/4a239013-3026-46be-96a0-2436825d04b0

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem solution (B : VerifierBase) (L : Lang) :
    InSOUP B L ↔ InOUP B L ∧ InCoOUP B L := by
  constructor
  · rintro ⟨p, Vacc, Vrej, w, hp, hVacc, hVrej, hlen, hcomp, hsAcc, hsRej⟩
    exact ⟨⟨p, Vacc, w, hp, hVacc, hlen, fun x hx => (hcomp x).1 hx |>.1, hsAcc⟩,
           ⟨p, Vrej, w, hp, hVrej, hlen, fun x hx => (hcomp x).2 hx |>.1, hsRej⟩⟩
  · rintro ⟨⟨p, Vp, wp, hp, hVp, hplen, hpComp, hpSound⟩,
            ⟨q, Vm, wm, hq, hVm, hqlen, hmComp, hmSound⟩⟩
    let b0 : Nat → Bool := fun n => @ite Bool (L (zeros n)) (Classical.propDecidable _) true false
    let wS : Nat → BitStr := fun n =>
      if b0 n = true then true :: (wp n ++ zeros (q n)) else false :: (zeros (p n) ++ wm n)
    let Vacc : BitStr → BitStr → Bool := fun x bu =>
      let b := bu.headD false
      let rest := bu.tail
      let n := x.length
      if b = true then
        Vp (zeros n) (rest.take (p n)) && (rest.drop (p n) == zeros (q n)) && Vp x (rest.take (p n))
      else
        Vm (zeros n) (rest.drop (p n)) && (rest.take (p n) == zeros (p n)) && !(Vm x (rest.drop (p n)))
    let Vrej : BitStr → BitStr → Bool := fun x bu =>
      let b := bu.headD false
      let rest := bu.tail
      let n := x.length
      if b = true then
        Vp (zeros n) (rest.take (p n)) && (rest.drop (p n) == zeros (q n)) && !(Vp x (rest.take (p n)))
      else
        Vm (zeros n) (rest.drop (p n)) && (rest.take (p n) == zeros (p n)) && Vm x (rest.drop (p n))
    have hpoly : B.IsPoly (fun n => 1 + (p n + q n)) := by
      have hs := B.poly_succ (B.poly_add hp hq)
      have heq : (fun n => 1 + (p n + q n)) = (fun n => (p n + q n) + 1) := by funext n; omega
      rw [heq]; exact hs
    have hwS_len : ∀ n, (wS n).length = 1 + (p n + q n) := by
      intro n
      by_cases h0 : L (zeros n)
      · have hb : b0 n = true := by simp [b0, h0]
        simp [wS, hb, List.length_append, hplen n, zeros]; omega
      · have hb : b0 n = false := by simp [b0, h0]
        simp [wS, hb, List.length_append, hqlen n, zeros]; omega
    refine ⟨fun n => 1 + (p n + q n), Vacc, Vrej, wS, hpoly,
            B.verif_soup_acc hp hq hVp hVm, B.verif_soup_rej hp hq hVp hVm, hwS_len, ?_, ?_, ?_⟩
    · -- Completeness on both L x and ¬L x
      intro x
      let n := x.length
      have hzn : (zeros n).length = n := List.length_replicate
      constructor
      · intro hx
        by_cases h0 : L (zeros n)
        · have hb : b0 n = true := by simp [b0, h0]
          have htake : (wp n ++ zeros (q n)).take (p n) = wp n := List.take_left' (hplen n)
          have hdrop : (wp n ++ zeros (q n)).drop (p n) = zeros (q n) := List.drop_left' (hplen n)
          have hvp0 : Vp (zeros n) (wp n) = true := by have h := hpComp (zeros n) h0; rw [hzn] at h; exact h
          have hvpx : Vp x (wp n) = true := hpComp x hx
          show Vacc x (wS n) = true ∧ Vrej x (wS n) = false; simp only [wS, hb, ite_true]; change (Vp (zeros n) ((wp n ++ zeros (q n)).take (p n)) && ((wp n ++ zeros (q n)).drop (p n) == zeros (q n)) && Vp x ((wp n ++ zeros (q n)).take (p n))) = true ∧ (Vp (zeros n) ((wp n ++ zeros (q n)).take (p n)) && ((wp n ++ zeros (q n)).drop (p n) == zeros (q n)) && !(Vp x ((wp n ++ zeros (q n)).take (p n)))) = false; simp [htake, hdrop, hvp0, hvpx]
        · have hb : b0 n = false := by simp [b0, h0]
          have htake : (zeros (p n) ++ wm n).take (p n) = zeros (p n) := List.take_left' (List.length_replicate)
          have hdrop : (zeros (p n) ++ wm n).drop (p n) = wm n := List.drop_left' (List.length_replicate)
          have hvm0 : Vm (zeros n) (wm n) = true := by have h := hmComp (zeros n) h0; rw [hzn] at h; exact h
          have hvmx : Vm x (wm n) = false := by
            cases hval : Vm x (wm n)
            · rfl
            · exfalso; exact (hmSound x (wm n) (hqlen n) hval).1 hx
          show Vacc x (wS n) = true ∧ Vrej x (wS n) = false; simp only [wS, hb, show (false = true) ↔ False by decide, ite_false]; change (Vm (zeros n) ((zeros (p n) ++ wm n).drop (p n)) && ((zeros (p n) ++ wm n).take (p n) == zeros (p n)) && !(Vm x ((zeros (p n) ++ wm n).drop (p n)))) = true ∧ (Vm (zeros n) ((zeros (p n) ++ wm n).drop (p n)) && ((zeros (p n) ++ wm n).take (p n) == zeros (p n)) && Vm x ((zeros (p n) ++ wm n).drop (p n))) = false; simp [htake, hdrop, hvm0, hvmx]
      · intro hnx
        by_cases h0 : L (zeros n)
        · have hb : b0 n = true := by simp [b0, h0]
          have htake : (wp n ++ zeros (q n)).take (p n) = wp n := List.take_left' (hplen n)
          have hdrop : (wp n ++ zeros (q n)).drop (p n) = zeros (q n) := List.drop_left' (hplen n)
          have hvp0 : Vp (zeros n) (wp n) = true := by have h := hpComp (zeros n) h0; rw [hzn] at h; exact h
          have hvpx : Vp x (wp n) = false := by
            cases hval : Vp x (wp n)
            · rfl
            · exfalso; exact hnx (hpSound x (wp n) (hplen n) hval).1
          show Vrej x (wS n) = true ∧ Vacc x (wS n) = false; simp only [wS, hb, ite_true]; change (Vp (zeros n) ((wp n ++ zeros (q n)).take (p n)) && ((wp n ++ zeros (q n)).drop (p n) == zeros (q n)) && !(Vp x ((wp n ++ zeros (q n)).take (p n)))) = true ∧ (Vp (zeros n) ((wp n ++ zeros (q n)).take (p n)) && ((wp n ++ zeros (q n)).drop (p n) == zeros (q n)) && Vp x ((wp n ++ zeros (q n)).take (p n))) = false; simp [htake, hdrop, hvp0, hvpx]
        · have hb : b0 n = false := by simp [b0, h0]
          have htake : (zeros (p n) ++ wm n).take (p n) = zeros (p n) := List.take_left' (List.length_replicate)
          have hdrop : (zeros (p n) ++ wm n).drop (p n) = wm n := List.drop_left' (List.length_replicate)
          have hvm0 : Vm (zeros n) (wm n) = true := by have h := hmComp (zeros n) h0; rw [hzn] at h; exact h
          have hvmx : Vm x (wm n) = true := hmComp x hnx
          show Vrej x (wS n) = true ∧ Vacc x (wS n) = false; simp only [wS, hb, show (false = true) ↔ False by decide, ite_false]; change (Vm (zeros n) ((zeros (p n) ++ wm n).drop (p n)) && ((zeros (p n) ++ wm n).take (p n) == zeros (p n)) && Vm x ((zeros (p n) ++ wm n).drop (p n))) = true ∧ (Vm (zeros n) ((zeros (p n) ++ wm n).drop (p n)) && ((zeros (p n) ++ wm n).take (p n) == zeros (p n)) && !(Vm x ((zeros (p n) ++ wm n).drop (p n)))) = false; simp [htake, hdrop, hvm0, hvmx]
    · -- Soundness & uniqueness of Vacc
      intro x u hu hacc
      let n := x.length
      have hzn : (zeros n).length = n := List.length_replicate
      cases u with
      | nil => simp only [List.length_nil] at hu; omega
      | cons b rest =>
          dsimp only at hu
          have hrest_len : rest.length = p n + q n := by simp only [List.length_cons] at hu; change rest.length + 1 = 1 + (p n + q n) at hu; omega
          let u1 := rest.take (p n); let u2 := rest.drop (p n)
          have hu1_len : u1.length = p n := by simp only [u1, List.length_take, hrest_len]; omega
          have hu2_len : u2.length = q n := by simp only [u2, List.length_drop, hrest_len]; omega
          have hsplit : rest = u1 ++ u2 := (List.take_append_drop (p n) rest).symm
          change (if b = true then Vp (zeros n) u1 && (u2 == zeros (q n)) && Vp x u1 else Vm (zeros n) u2 && (u1 == zeros (p n)) && !(Vm x u2)) = true at hacc
          cases b
          · simp only [show (false = true) ↔ False by decide, ite_false, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hacc
            rcases hacc with ⟨⟨hvm0, hu1z⟩, hvmx_f⟩
            rcases hmSound (zeros n) u2 (by rw [hzn]; exact hu2_len) hvm0 with ⟨hnot0, hu2eq⟩
            rw [hzn] at hu2eq
            have hb : b0 n = false := by simp [b0, hnot0]
            have hlx : L x := by
              by_cases hl : L x
              · exact hl
              · exfalso; have ht := hmComp x hl; rw [← hu2eq] at ht; rw [ht] at hvmx_f; cases hvmx_f
            exact ⟨hlx, by change false :: rest = wS n; simp only [wS, hb, show (false = true) ↔ False by decide, ite_false]; rw [hsplit, hu1z, hu2eq]⟩
          · simp only [ite_true, Bool.and_eq_true, beq_iff_eq] at hacc
            rcases hacc with ⟨⟨hvp0, hu2z⟩, hvpx⟩
            rcases hpSound (zeros n) u1 (by rw [hzn]; exact hu1_len) hvp0 with ⟨h0, hu1eq⟩
            rw [hzn] at hu1eq
            have hb : b0 n = true := by simp [b0, h0]
            rcases hpSound x u1 hu1_len hvpx with ⟨hlx, _⟩
            exact ⟨hlx, by change true :: rest = wS n; simp only [wS, hb, ite_true]; rw [hsplit, hu1eq, hu2z]⟩
    · -- Soundness & uniqueness of Vrej
      intro x u hu hrej
      let n := x.length
      have hzn : (zeros n).length = n := List.length_replicate
      cases u with
      | nil => simp only [List.length_nil] at hu; omega
      | cons b rest =>
          dsimp only at hu
          have hrest_len : rest.length = p n + q n := by simp only [List.length_cons] at hu; change rest.length + 1 = 1 + (p n + q n) at hu; omega
          let u1 := rest.take (p n); let u2 := rest.drop (p n)
          have hu1_len : u1.length = p n := by simp only [u1, List.length_take, hrest_len]; omega
          have hu2_len : u2.length = q n := by simp only [u2, List.length_drop, hrest_len]; omega
          have hsplit : rest = u1 ++ u2 := (List.take_append_drop (p n) rest).symm
          change (if b = true then Vp (zeros n) u1 && (u2 == zeros (q n)) && !(Vp x u1) else Vm (zeros n) u2 && (u1 == zeros (p n)) && Vm x u2) = true at hrej
          cases b
          · simp only [show (false = true) ↔ False by decide, ite_false, Bool.and_eq_true, beq_iff_eq] at hrej
            rcases hrej with ⟨⟨hvm0, hu1z⟩, hvmx⟩
            rcases hmSound (zeros n) u2 (by rw [hzn]; exact hu2_len) hvm0 with ⟨hnot0, hu2eq⟩
            rw [hzn] at hu2eq
            have hb : b0 n = false := by simp [b0, hnot0]
            rcases hmSound x u2 hu2_len hvmx with ⟨hnlx, _⟩
            exact ⟨hnlx, by change false :: rest = wS n; simp only [wS, hb, show (false = true) ↔ False by decide, ite_false]; rw [hsplit, hu1z, hu2eq]⟩
          · simp only [ite_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hrej
            rcases hrej with ⟨⟨hvp0, hu2z⟩, hvpx_f⟩
            rcases hpSound (zeros n) u1 (by rw [hzn]; exact hu1_len) hvp0 with ⟨h0, hu1eq⟩
            rw [hzn] at hu1eq
            have hb : b0 n = true := by simp [b0, h0]
            have hnlx : ¬L x := by
              intro hlx; have ht := hpComp x hlx; rw [← hu1eq] at ht; rw [ht] at hvpx_f; cases hvpx_f
            exact ⟨hnlx, by change true :: rest = wS n; simp only [wS, hb, ite_true]; rw [hsplit, hu1eq, hu2z]⟩
