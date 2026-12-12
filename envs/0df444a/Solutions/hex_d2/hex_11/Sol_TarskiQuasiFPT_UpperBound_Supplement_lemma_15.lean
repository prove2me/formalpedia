-- Prove2me | solution 1 for TarskiQuasiFPT.UpperBound.Supplement.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:46:21.861307+00:00
-- url     : https://prove2.me/submissions/0ea9be28-2c16-4ec0-8e96-b7531616c277

import Definitions.hex_b2.hex_21.Def_TarskiQuasiFPT_UpperBound_Supplement_LowerBound

open TarskiQuasiFPT.UpperBound TarskiQuasiFPT.UpperBound.Supplement

private theorem pairFixed {n k : ℕ} (H : Point n k → Point n k) (P : Point n k)
    (hP : ∀ x, H x = x ↔ x = P) (x u : Point n k) :
    G H (x, u) = (x, u) ↔ x = P ∧ u = complement P := by
  have hinv (z : Point n k) : complement (complement z) = z := by
    funext i
    exact Fin.rev_rev _
  constructor
  · intro h
    have hx : H x = x := congrArg Prod.fst h
    have hu : complement (H (complement u)) = u := congrArg Prod.snd h
    have hfix := congrArg complement hu
    rw [hinv] at hfix
    have he := (hP _).mp hfix
    exact ⟨(hP x).mp hx, by rw [← he, hinv]⟩
  · rintro ⟨rfl, rfl⟩
    have hp := (hP _).mpr rfl
    simp only [G, hp, hinv]

private theorem globalInverse {n k m : ℕ} (t : Fin m) (Z : Pair n k) :
    toLocal t (toGlobal t Z) = Z := by
  have coord (u : Fin n) : localCoord t (globalCoord t u) = u := by
    apply Fin.ext
    dsimp only [localCoord, globalCoord]
    have hu := u.isLt
    omega
  apply Prod.ext <;> funext i <;> exact coord _

private theorem signBit {m : ℕ} (t : Fin m) (a : ℕ) :
    (cSign t a).toNat = if a ≤ t.val + 1 then 1 else 0 := by
  by_cases h : a ≤ t.val + 1 <;> simp [cSign, h]

theorem solution {n k m : ℕ} (D : PMF (Point n k → Point n k))
    (hD : ∀ H ∈ D.support, Monotone H ∧ HasUniqueFixedPoint H)
    (Hs : Fin m → Point n k → Point n k) (hHs : ∀ t, Hs t ∈ D.support)
    (P : Fin m → Point n k) (hP : ∀ t, Hs t (P t) = P t) (tstar : Fin m) :
    ∀ W : AmpPoint m n k, ampFun Hs tstar W = W ↔
      W = (tstar, tstar, toGlobal tstar (P tstar, complement (P tstar)),
        toGlobal tstar (P tstar, complement (P tstar))) := by
  let Z (t : Fin m) : Pair n k := (P t, complement (P t))
  have uniq (t : Fin m) (x : Point n k) : Hs t x = x ↔ x = P t := by
    have hu : ∃! y, Hs t y = y := (hD _ (hHs t)).2
    exact ⟨fun hx => hu.unique hx (hP t), by rintro rfl; exact hP t⟩
  have fixed (t : Fin m) (U : Pair n k) : G (Hs t) U = U ↔ U = Z t := by
    rcases U with ⟨x, u⟩
    simpa only [Z, Prod.mk.injEq] using pairFixed (Hs t) (P t) (uniq t) x u
  have output (t : Fin m) (X : Pair (m * n) k)
      (hx : toGlobal t (G (Hs t) (toLocal t X)) = X) : X = toGlobal t (Z t) := by
    have h := congrArg (toLocal t) hx
    rw [globalInverse] at h
    have hz := (fixed t _).mp h
    rw [hz, (fixed t (Z t)).mpr rfl] at hx
    exact hx.symm
  have sign (t : Fin m) (c : Bool) : signFn (Hs t) c (Z t) = c.toNat := by
    simp [signFn, Z, hP]
  intro W
  change ampFun Hs tstar W = W ↔
    W = (tstar, tstar, toGlobal tstar (Z tstar), toGlobal tstar (Z tstar))
  constructor
  · rcases W with ⟨a, b, X, Y⟩
    intro hw
    have hx := output a X (congrArg (fun V : AmpPoint m n k => V.2.2.1) hw)
    have hy := output b Y (congrArg (fun V : AmpPoint m n k => V.2.2.2) hw)
    have ha : b.val + signFn (Hs b) (cSign tstar (b.val + 1)) (toLocal b Y) - 1 = a.val :=
      congrArg (fun V : AmpPoint m n k => V.1.val) hw
    have hb : min (m - 1)
        (a.val + signFn (Hs a) (cSign tstar (a.val + 2)) (toLocal a X)) = b.val :=
      congrArg (fun V : AmpPoint m n k => V.2.1.val) hw
    rw [hy, globalInverse, sign, signBit] at ha
    rw [hx, globalInverse, sign, signBit] at hb
    have hab : a.val = tstar.val ∧ b.val = tstar.val := by
      have hlt := tstar.isLt
      split at ha <;> split at hb <;> omega
    rw [hx, hy, Fin.ext hab.1, Fin.ext hab.2]
  · intro hw
    rw [hw]
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext ?_ ?_))
    · change tstar.val + signFn (Hs tstar) (cSign tstar (tstar.val + 1))
        (toLocal tstar (toGlobal tstar (Z tstar))) - 1 = tstar.val
      rw [globalInverse, sign, signBit, if_pos (le_refl _)]
      omega
    · change min (m - 1) (tstar.val + signFn (Hs tstar) (cSign tstar (tstar.val + 2))
        (toLocal tstar (toGlobal tstar (Z tstar)))) = tstar.val
      rw [globalInverse, sign, signBit, if_neg (by omega)]
      have hlt := tstar.isLt
      omega
    all_goals
      change toGlobal tstar (G (Hs tstar) (toLocal tstar (toGlobal tstar (Z tstar)))) =
        toGlobal tstar (Z tstar)
      rw [globalInverse, (fixed tstar (Z tstar)).mpr rfl]
