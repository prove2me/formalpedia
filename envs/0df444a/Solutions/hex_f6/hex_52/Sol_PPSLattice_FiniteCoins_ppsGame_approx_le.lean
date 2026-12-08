-- Prove2me | solution 1 for PPSLattice.FiniteCoins.ppsGame_approx_le
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T22:28:00.0914+00:00
-- url     : https://prove2.me/submissions/9bdb98ab-8a75-45ef-a31d-a20185768669

import Definitions.hex_92.hex_4a.Def_PPSLattice_ppsGame

open QAlgorithms.Complexity
open scoped ENNReal
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

/-- A one-sided statistical error bound holding after any randomized Boolean postprocessing. -/
private def LawLE {α : Type} (p q : PMF α) (ε : ℝ≥0∞) : Prop :=
  ∀ (test : α → PMF Bool) (b : Bool), (p.bind test) b ≤ (q.bind test) b + ε

private theorem bind_le_uniform {α β : Type} (p : PMF α) (f g : α → PMF β) (b : β)
    (ε : ℝ≥0∞) (h : ∀ a, f a b ≤ g a b + ε) :
    (p.bind f) b ≤ (p.bind g) b + ε := by
  rw [PMF.bind_apply, PMF.bind_apply, ← one_mul ε, ← p.tsum_coe, ← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro a
  rw [← mul_add]
  exact mul_le_mul_right (h a) _

private theorem bind_compare {α : Type} (p q : PMF α) (f g : α → PMF Bool)
    (b : Bool) (δ ε : ℝ≥0∞) (hLaw : LawLE p q δ) (h : ∀ a, f a b ≤ g a b + ε) :
    (p.bind f) b ≤ (q.bind g) b + (δ + ε) := by
  calc
    _ ≤ (p.bind g) b + ε := bind_le_uniform _ _ _ _ _ h
    _ ≤ ((q.bind g) b + δ) + ε := by gcongr; exact hLaw g b
    _ = _ := add_assoc ..

/-- Replacing each encryption and key-generation law by an approximation costs at most
one error allowance per activation in the adaptive continuation of the PPS experiment. -/
private theorem ppsRun_approx_le (E E' : PPS) (A : RestrictedDec.Adversary) (lam N : ℕ)
    (crs msk : Str) (istar : ℕ) (payload : Bool) (ε : ℝ≥0∞)
    (hEnc : ∀ i mu, LawLE (E.skEnc lam N crs msk i mu) (E'.skEnc lam N crs msk i mu) ε)
    (hKey : ∀ S, LawLE (E.kgen lam N crs msk S) (E'.kgen lam N crs msk S) ε)
    (fuel : ℕ) (s input : Str) (b : Bool) :
    (ppsRun E A lam N crs msk istar payload fuel s input) b ≤
      (ppsRun E' A lam N crs msk istar payload fuel s input) b + (fuel : ℝ≥0∞) * ε := by
  induction fuel generalizing s input with
  | zero => simp [ppsRun]
  | succ fuel ih =>
    simp only [ppsRun]
    apply bind_le_uniform
    intro r
    have hsucc : ((fuel + 1 : ℕ) : ℝ≥0∞) * ε = (fuel : ℝ≥0∞) * ε + ε := by
      simp [add_mul]
    cases decPMove r.2 with
    | query i mu =>
      by_cases hOK : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam
      · simp only [if_pos hOK]
        have hc := bind_compare (E.skEnc lam N crs msk i mu) (E'.skEnc lam N crs msk i mu)
          (ppsRun E A lam N crs msk istar payload fuel r.1)
          (ppsRun E' A lam N crs msk istar payload fuel r.1) b ε ((fuel : ℝ≥0∞)*ε)
          (hEnc i mu) (ih r.1)
        simpa only [hsucc, add_comm ε] using hc
      · simp only [if_neg hOK, hsucc]
        exact (ih r.1 []).trans (add_le_add le_rfl (le_add_right le_rfl))
    | setS S =>
      by_cases hOK : S ⊆ Finset.Icc 1 N ∧ ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
      · simp only [if_pos hOK, hsucc]
        cases fuel with
        | zero =>
          simpa only [Nat.cast_zero, zero_mul, zero_add] using hKey S (fun _ => PMF.uniformOfFintype Bool) b
        | succ remaining =>
          have hc := hKey S (fun sk => (A.activate lam r.1 sk).bind fun r' =>
            match decPMove r'.2 with
            | .guess guess => PMF.pure guess
            | _ => PMF.uniformOfFintype Bool) b
          have hε : ε ≤ (remaining.succ : ℝ≥0∞) * ε + ε := le_add_left le_rfl
          exact hc.trans (add_le_add le_rfl hε)
      · simp only [if_neg hOK]
        exact le_add_right le_rfl
    | guess guess =>
      exact le_add_right le_rfl

private theorem score_apply_true (law : PMF Bool) (b : Bool) :
    (law.map (fun x => decide (x = b))) true = law b := by
  rw [PMF.map_apply, tsum_fintype]
  cases b <;> simp [Fintype.univ_bool]

private theorem challenge_compare (E E' : PPS) (lam N i : ℕ) (crs msk : Str) (coins : PMF Str)
    (choice : Bool) (ε : ℝ≥0∞)
    (hPk : LawLE (E.pkEnc lam N crs i) (E'.pkEnc lam N crs i) ε)
    (hSk : ∀ mu, LawLE (E.skEnc lam N crs msk i mu) (E'.skEnc lam N crs msk i mu) ε) :
    LawLE (if choice then coins.bind (E.skEnc lam N crs msk i) else E.pkEnc lam N crs i)
      (if choice then coins.bind (E'.skEnc lam N crs msk i) else E'.pkEnc lam N crs i) ε := by
  cases choice with
  | false => exact hPk
  | true =>
    intro test event
    simp only [↓reduceIte, PMF.bind_bind]
    exact bind_le_uniform _ _ _ _ _ (fun mu => hSk mu test event)

/-- Uniform per-call changes to the PPS algorithm laws add at most three initial allowances
and one per continuation activation in the concrete security experiment. -/
private theorem ppsGameApprox (E E' : PPS) (A : RestrictedDec.Adversary) (lam : ℕ)
    (payload : Bool) (ε : ℝ≥0∞)
    (hCrs : ∀ N, LawLE (E.gsetup lam N) (E'.gsetup lam N) ε)
    (hMsk : ∀ N crs, LawLE (E.mskgen lam N crs) (E'.mskgen lam N crs) ε)
    (hPk : ∀ N crs i, LawLE (E.pkEnc lam N crs i) (E'.pkEnc lam N crs i) ε)
    (hSk : ∀ N crs msk i mu, LawLE (E.skEnc lam N crs msk i mu) (E'.skEnc lam N crs msk i mu) ε)
    (hKey : ∀ N crs msk S, LawLE (E.kgen lam N crs msk S) (E'.kgen lam N crs msk S) ε) :
    (ppsGame payload E A lam) true ≤ (ppsGame payload E' A lam) true +
      ((A.p.eval lam + 3 : ℕ) : ℝ≥0∞) * ε := by
  let δ := ((A.p.eval lam : ℕ) : ℝ≥0∞) * ε
  have hδ : ((A.p.eval lam + 3 : ℕ) : ℝ≥0∞) * ε = ε + (ε + (ε + δ)) := by
    simp [δ, add_mul]
    ring
  rw [hδ]
  unfold ppsGame
  apply bind_le_uniform
  intro r
  let fs := BeyondDS.untup r.2
  let N := decBin (fs.getD 0 [])
  let i := decBin (fs.getD 1 [])
  let mu := fs.getD 2 []
  by_cases hOK : i ∈ Finset.Icc 1 N ∧ (payload = true → mu.length = lam)
  · dsimp only
    simp only [fs, N, i, mu] at hOK
    simp only [if_pos hOK]
    apply bind_le_uniform
    intro b
    apply bind_compare _ _ _ _ true ε (ε + (ε + δ)) (hCrs N)
    intro crs
    apply bind_compare _ _ _ _ true ε (ε + δ) (hMsk N crs)
    intro msk
    apply bind_compare _ _ _ _ true ε δ
      (challenge_compare E E' lam N i crs msk (if payload then PMF.pure mu else AvgPHETH.uniformDist lam)
        b ε (hPk N crs i) (hSk N crs msk i))
    intro ct
    rw [score_apply_true, score_apply_true]
    exact ppsRun_approx_le E E' A lam N crs msk i payload ε (hSk N crs msk) (hKey N crs msk)
      (A.p.eval lam) r.1 (BeyondDS.tup [crs,ct]) b
  · dsimp only
    simp only [fs, N, i, mu] at hOK
    simp only [if_neg hOK]
    exact le_add_right le_rfl

theorem _root_.solution (E E' : PPS) (A : RestrictedDec.Adversary) (lam : ℕ)
    (payload : Bool) (ε : ℝ≥0∞)
    (hCrs : ∀ N, ∀ (test : Str → PMF Bool) (b : Bool),
      ((E.gsetup lam N).bind test) b ≤ ((E'.gsetup lam N).bind test) b + ε)
    (hMsk : ∀ N crs, ∀ (test : Str → PMF Bool) (b : Bool),
      ((E.mskgen lam N crs).bind test) b ≤ ((E'.mskgen lam N crs).bind test) b + ε)
    (hPk : ∀ N crs i, ∀ (test : Str → PMF Bool) (b : Bool),
      ((E.pkEnc lam N crs i).bind test) b ≤ ((E'.pkEnc lam N crs i).bind test) b + ε)
    (hSk : ∀ N crs msk i mu, ∀ (test : Str → PMF Bool) (b : Bool),
      ((E.skEnc lam N crs msk i mu).bind test) b ≤ ((E'.skEnc lam N crs msk i mu).bind test) b + ε)
    (hKey : ∀ N crs msk S, ∀ (test : Str → PMF Bool) (b : Bool),
      ((E.kgen lam N crs msk S).bind test) b ≤ ((E'.kgen lam N crs msk S).bind test) b + ε) :
    (ppsGame payload E A lam) true ≤ (ppsGame payload E' A lam) true +
      ((A.p.eval lam + 3 : ℕ) : ℝ≥0∞) * ε :=
  ppsGameApprox E E' A lam payload ε hCrs hMsk hPk hSk hKey

end PPSLattice.FiniteCoins

#print axioms solution
