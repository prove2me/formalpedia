-- Prove2me | solution 1 for ClassNumberFormula.not_factorsThrough_proper_of_fund_one_mod_four
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-29T12:34:09.536395+00:00
-- url     : https://prove2.me/submissions/a8cf380a-3e17-4b34-ada9-b910e9e223c8

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker

open NumberField DirichletCharacter
open ClassNumberFormula

/-- Glue lemma: if `χ` factors through `m`, then `χ p = 1` for every `p ≡ 1 [MOD m]`
coprime to the level. Assembled from `factorsThrough_iff_ker_unitsMap`: the unit of `p`
at the level maps to `1` under `ZMod.unitsMap`, hence lies in the kernel of `χ.toUnitHom`. -/
theorem aux_glue {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {m p : ℕ}
    (hm : m ∣ N) (hft : DirichletCharacter.FactorsThrough χ m)
    (hpm : p ≡ 1 [MOD m]) (hpc : p.Coprime N) : χ p = 1 := by
  have hker : (ZMod.unitsMap hm).ker ≤ χ.toUnitHom.ker :=
    (DirichletCharacter.factorsThrough_iff_ker_unitsMap hm).mp hft
  set u : (ZMod N)ˣ := ZMod.unitOfCoprime p hpc with hu
  have hum : ZMod.unitsMap hm u = 1 := by
    apply Units.ext
    have h1 : ((ZMod.unitsMap hm u : (ZMod m)ˣ) : ZMod m) = (p : ZMod m) := by
      rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime]
      exact ZMod.cast_natCast (R := ZMod m) hm p
    have h2 : (p : ZMod m) = ((1 : (ZMod m)ˣ) : ZMod m) := by
      rw [Units.val_one, ← Nat.cast_one]
      exact (ZMod.natCast_eq_natCast_iff p 1 m).mpr hpm
    rw [h1, h2]
  have hu1 : χ.toUnitHom u = 1 := MonoidHom.mem_ker.mp (hker (MonoidHom.mem_ker.mpr hum))
  have h3 : χ u = 1 := by
    have h := congrArg (fun v : ℂˣ => (v : ℂ)) hu1
    rwa [MulChar.coe_toUnitHom, Units.val_one] at h
  have h4 : (u : ZMod N) = (p : ZMod N) := ZMod.coe_unitOfCoprime p hpc
  calc χ p = χ u := by rw [h4]
    _ = 1 := h3

theorem solution (d : ℤ)
    (hd : 2 < |d|) (h1 : d ≠ 1) (hmod : d % 4 = 1) (hsq : Squarefree d)
    (χ : DirichletCharacter ℂ d.natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol d n : ℂ))
    (m : ℕ) (hm : m ∣ d.natAbs) (hm_lt : m < d.natAbs) :
    ¬ DirichletCharacter.FactorsThrough χ m := by
  -- Basic facts about `N = d.natAbs`.
  have hNcast : (d.natAbs : ℤ) = |d| := by
    by_cases h : 0 ≤ d
    · rw [Int.natAbs_of_nonneg h, abs_of_nonneg h]
    · have h' : d < 0 := lt_of_not_ge h
      rw [Int.ofNat_natAbs_of_nonpos (le_of_lt h'), abs_of_neg h']
  have hNgt : 2 < d.natAbs := by
    have h : (2 : ℤ) < (d.natAbs : ℤ) := by rw [hNcast]; exact hd
    exact_mod_cast h
  have hN0 : d.natAbs ≠ 0 := by omega
  haveI : NeZero d.natAbs := ⟨hN0⟩
  have hsqN : Squarefree d.natAbs := Int.squarefree_natAbs.mpr hsq
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
    omega
  -- `d` is odd, hence so is `N`.
  have hdodd : d % 2 = 1 := by omega
  have hNodd : Odd d.natAbs := by
    rw [Nat.odd_iff]
    by_contra hcon
    have h20 : d.natAbs % 2 = 0 := by
      have hlt : d.natAbs % 2 < 2 := Nat.mod_lt _ (by norm_num)
      omega
    have h2dvd : (2 : ℤ) ∣ d := by
      rw [← Int.natAbs_dvd_natAbs]
      exact_mod_cast Nat.dvd_of_mod_eq_zero h20
    obtain ⟨k, hk⟩ := h2dvd
    omega
  -- Missing prime: some prime `ℓ ∣ N` does not divide `m`.
  obtain ⟨ℓ, hℓp, hℓN, hℓm⟩ : ∃ ℓ, ℓ.Prime ∧ ℓ ∣ d.natAbs ∧ ¬ ℓ ∣ m := by
    by_contra hcon
    push_neg at hcon
    have hNm : d.natAbs ∣ m := by
      rw [← Nat.factorization_le_iff_dvd hN0 hm0]
      intro q
      by_cases hq : q.Prime
      · by_cases hqd : q ∣ d.natAbs
        · have hqm : q ∣ m := hcon q hq hqd
          have h1 := (hq.dvd_iff_one_le_factorization hm0).mp hqm
          have h2 := hsqN.natFactorization_le_one q
          omega
        · rw [Nat.factorization_eq_zero_of_not_dvd hqd]
          exact Nat.zero_le _
      · have hz : d.natAbs.factorization q = 0 :=
          Nat.factorization_eq_zero_of_not_prime _ hq
        rw [hz]
        exact Nat.zero_le _
    have : d.natAbs = m := Nat.dvd_antisymm hNm hm
    omega
  haveI : Fact ℓ.Prime := ⟨hℓp⟩
  have hℓ0 : ℓ ≠ 0 := hℓp.ne_zero
  have hℓ2 : ℓ ≠ 2 := by
    rintro rfl
    have hNmod2 : d.natAbs % 2 = 1 := Nat.odd_iff.mp hNodd
    obtain ⟨k, hk⟩ := hℓN
    omega
  -- Non-residue `r` modulo `ℓ`.
  obtain ⟨a₀, ha₀⟩ := quadraticChar_exists_neg_one (F := ZMod ℓ) (by
    rw [ZMod.ringChar_zmod_n]; exact hℓ2)
  set r := a₀.val with hrdef
  have hrlt : r < ℓ := ZMod.val_lt a₀
  have hrcast : ((r : ℤ) : ZMod ℓ) = a₀ := by
    rw [Int.cast_natCast]
    exact ZMod.natCast_zmod_val a₀
  have hr : legendreSym ℓ (r : ℤ) = -1 := by
    show quadraticChar (ZMod ℓ) ((r : ℤ) : ZMod ℓ) = -1
    rw [hrcast]; exact ha₀
  have hℓr : ¬ ℓ ∣ r := by
    intro hdiv
    have h0 : ((r : ℤ) : ZMod ℓ) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast hdiv
    rw [h0] at hrcast
    rw [← hrcast, quadraticChar_zero] at ha₀
    exact absurd ha₀ (by norm_num)
  -- CRT residue `a`: `a ≡ 1 [MOD N/ℓ]`, `a ≡ r [MOD ℓ]`.
  have hℓsq : ¬ ℓ ∣ d.natAbs / ℓ := by
    intro hdiv
    have hmul : ℓ * ℓ ∣ d.natAbs := (Nat.dvd_div_iff_mul_dvd hℓN).mp hdiv
    have hunit : IsUnit ℓ := hsqN ℓ hmul
    rw [Nat.isUnit_iff] at hunit
    exact hℓp.ne_one hunit
  have hcopNℓ : (d.natAbs / ℓ).Coprime ℓ :=
    (hℓp.coprime_iff_not_dvd.mpr hℓsq).symm
  set a := (Nat.chineseRemainder hcopNℓ 1 r).val with hadef
  have ha1 : a ≡ 1 [MOD d.natAbs / ℓ] := (Nat.chineseRemainder hcopNℓ 1 r).prop.1
  have har : a ≡ r [MOD ℓ] := (Nat.chineseRemainder hcopNℓ 1 r).prop.2
  -- `m ∣ N / ℓ`, hence `a ≡ 1 [MOD m]`.
  have hcopmℓ : m.Coprime ℓ := (hℓp.coprime_iff_not_dvd.mpr hℓm).symm
  have hmdiv : m ∣ d.natAbs / ℓ := by
    have hN : d.natAbs = ℓ * (d.natAbs / ℓ) := (Nat.mul_div_cancel' hℓN).symm
    have hmdvd : m ∣ ℓ * (d.natAbs / ℓ) := hN ▸ hm
    exact hcopmℓ.dvd_of_dvd_mul_left hmdvd
  have ha1m : a ≡ 1 [MOD m] := Nat.ModEq.of_dvd hmdiv ha1
  -- `a` is coprime to `N`.
  have hacopℓ : a.Coprime ℓ := by
    have h := har.gcd_eq
    show Nat.gcd a ℓ = 1
    rw [h]
    exact (hℓp.coprime_iff_not_dvd.mpr hℓr).symm
  have hacopNℓ : a.Coprime (d.natAbs / ℓ) := by
    have h := ha1.gcd_eq
    show Nat.gcd a (d.natAbs / ℓ) = 1
    rw [h]
    exact Nat.gcd_one_left _
  have hacop : a.Coprime d.natAbs := by
    have hN : d.natAbs = ℓ * (d.natAbs / ℓ) := (Nat.mul_div_cancel' hℓN).symm
    rw [hN, Nat.coprime_mul_iff_right]
    exact ⟨hacopℓ, hacopNℓ⟩
  -- Dirichlet: a prime `p > N` in the class of `a`.
  obtain ⟨p, hpgt, hpp, hpa⟩ := Nat.forall_exists_prime_gt_and_modEq d.natAbs hN0 hacop
  have hp1m : p ≡ 1 [MOD m] := (Nat.ModEq.of_dvd hm hpa).trans ha1m
  have hpcop : p.Coprime d.natAbs := by
    show Nat.gcd p d.natAbs = 1
    rw [hpa.gcd_eq]
    exact hacop
  have hp2 : p ≠ 2 := by omega
  have hpodd : Odd p := hpp.odd_of_ne_two hp2
  -- Evaluation: `kroneckerSymbol d p = -1`.
  have hfact2 : p.factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdiv
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp hdiv).symm
  have hkron : kroneckerSymbol d p = jacobiSym d p := by
    unfold ClassNumberFormula.kroneckerSymbol
    rw [if_neg (by omega : p ≠ 0), hfact2]
    simp
  -- Reciprocity step: `J(d | p) = J(p | N)`.
  have hJ : jacobiSym d p = jacobiSym (p : ℤ) d.natAbs := by
    by_cases hd0 : 0 ≤ d
    · have hdN : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd0
      have hN4 : d.natAbs % 4 = 1 := by
        have h : ((d.natAbs % 4 : ℕ) : ℤ) = 1 := by
          rw [← Int.ofNat_mod_ofNat, hdN]; exact hmod
        have hlt : d.natAbs % 4 < 4 := Nat.mod_lt _ (by norm_num)
        omega
      have h := jacobiSym.quadratic_reciprocity_one_mod_four (a := d.natAbs) (b := p) hN4 hpodd
      rwa [hdN] at h
    · have hd0' : d < 0 := lt_of_not_ge hd0
      have hdN : (d.natAbs : ℤ) = -d := Int.ofNat_natAbs_of_nonpos (le_of_lt hd0')
      have hN4 : d.natAbs % 4 = 3 := by
        have h : ((d.natAbs % 4 : ℕ) : ℤ) = 3 := by
          rw [← Int.ofNat_mod_ofNat, hdN]; omega
        have hlt : d.natAbs % 4 < 4 := Nat.mod_lt _ (by norm_num)
        omega
      have hd_eq : d = -((d.natAbs : ℤ)) := by rw [hdN, neg_neg]
      have hNodd2 : (d.natAbs / 2) % 2 = 1 := by omega
      have hfac : (-1 : ℤ) ^ (d.natAbs / 2 * (p / 2)) = ZMod.χ₄ (p : ZMod 4) := by
        have hodd : _root_.Odd (d.natAbs / 2) := Nat.odd_iff.mpr hNodd2
        rw [pow_mul, hodd.neg_one_pow]
        exact (ZMod.χ₄_eq_neg_one_pow (n := p) (Nat.odd_iff.mp hpodd)).symm
      have hχ4sq : (ZMod.χ₄ (p : ZMod 4)) ^ 2 = 1 := by
        rw [ZMod.χ₄_eq_neg_one_pow (n := p) (Nat.odd_iff.mp hpodd), ← pow_mul]
        exact Even.neg_one_pow ⟨p / 2, by ring⟩
      calc jacobiSym d p = jacobiSym (-((d.natAbs : ℤ))) p :=
          congrArg (fun x : ℤ => jacobiSym x p) hd_eq
        _ = ZMod.χ₄ (p : ZMod 4) * jacobiSym ((d.natAbs : ℤ)) p := jacobiSym.neg _ hpodd
        _ = ZMod.χ₄ (p : ZMod 4) * ((-1 : ℤ) ^ (d.natAbs / 2 * (p / 2)) * jacobiSym (p : ℤ) d.natAbs) := by
            rw [jacobiSym.quadratic_reciprocity hNodd hpodd]
        _ = jacobiSym (p : ℤ) d.natAbs := by
            rw [hfac, ← mul_assoc, ← pow_two, hχ4sq, one_mul]
  -- `J(p | N) = -1` by splitting `N = ℓ * (N/ℓ)`.
  have hJN : jacobiSym (p : ℤ) d.natAbs = -1 := by
    have hN : d.natAbs = ℓ * (d.natAbs / ℓ) := (Nat.mul_div_cancel' hℓN).symm
    have hNℓ0 : d.natAbs / ℓ ≠ 0 := by
      intro hzero
      have h := Nat.mul_div_cancel' hℓN
      rw [hzero, mul_zero] at h
      omega
    have hJ1 : jacobiSym (p : ℤ) (d.natAbs / ℓ) = 1 := by
      have hNdvd : d.natAbs / ℓ ∣ d.natAbs := ⟨ℓ, (Nat.div_mul_cancel hℓN).symm⟩
      have hmod1 : p ≡ 1 [MOD d.natAbs / ℓ] := (Nat.ModEq.of_dvd hNdvd hpa).trans ha1
      have hpk : (p : ℤ) % ((d.natAbs / ℓ : ℕ) : ℤ) = ((1 % (d.natAbs / ℓ) : ℕ) : ℤ) := by
        rw [Int.ofNat_mod_ofNat]
        congr 1
      calc jacobiSym (p : ℤ) (d.natAbs / ℓ)
          = jacobiSym ((p : ℤ) % ((d.natAbs / ℓ : ℕ) : ℤ)) (d.natAbs / ℓ) :=
            jacobiSym.mod_left _ _
        _ = jacobiSym ((1 % (d.natAbs / ℓ) : ℕ) : ℤ) (d.natAbs / ℓ) := by rw [hpk]
        _ = 1 := by
            by_cases hk1 : d.natAbs / ℓ = 1
            · rw [hk1]; exact jacobiSym.one_right _
            · have h1lt : 1 < d.natAbs / ℓ :=
                Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hNℓ0, hk1⟩
              have h1mod : (1 % (d.natAbs / ℓ) : ℕ) = 1 := Nat.mod_eq_of_lt h1lt
              rw [h1mod]; exact jacobiSym.one_left _
    have hJℓ : jacobiSym (p : ℤ) ℓ = -1 := by
      have hmodℓ : (p : ℤ) ≡ (r : ℤ) [ZMOD ℓ] := by
        rw [Int.natCast_modEq_iff]
        exact (Nat.ModEq.of_dvd hℓN hpa).trans har
      have hmodℓ' : (p : ℤ) % (ℓ : ℤ) = (r : ℤ) % (ℓ : ℤ) := hmodℓ
      have hreq : (r : ℤ) % (ℓ : ℤ) = (r : ℤ) :=
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hrlt)
      calc jacobiSym (p : ℤ) ℓ = legendreSym ℓ (p : ℤ) :=
          (jacobiSym.legendreSym.to_jacobiSym ℓ (p : ℤ)).symm
        _ = legendreSym ℓ (r : ℤ) := by
            have e1 : legendreSym ℓ (p : ℤ) = legendreSym ℓ ((p : ℤ) % (ℓ : ℤ)) :=
              legendreSym.mod ℓ _
            have e2 : legendreSym ℓ (r : ℤ) = legendreSym ℓ ((r : ℤ) % (ℓ : ℤ)) :=
              legendreSym.mod ℓ _
            rw [e1, e2, hmodℓ', hreq]
        _ = -1 := hr
    calc jacobiSym (p : ℤ) d.natAbs
        = jacobiSym (p : ℤ) (ℓ * (d.natAbs / ℓ)) :=
          congrArg (fun k => jacobiSym (p : ℤ) k) hN
      _ = jacobiSym (p : ℤ) ℓ * jacobiSym (p : ℤ) (d.natAbs / ℓ) :=
          jacobiSym.mul_right' _ hℓ0 hNℓ0
      _ = -1 := by rw [hJℓ, hJ1, neg_mul, one_mul]
  have heval : kroneckerSymbol d p = -1 := by rw [hkron, hJ, hJN]
  -- Contradiction with the glue lemma.
  intro hft
  have h1 : χ p = 1 := aux_glue χ hm hft hp1m hpcop
  have h2 : χ p = -1 := by
    rw [hχ p, heval]
    norm_num
  rw [h1] at h2
  exact (by norm_num : (1 : ℂ) ≠ -1) h2
