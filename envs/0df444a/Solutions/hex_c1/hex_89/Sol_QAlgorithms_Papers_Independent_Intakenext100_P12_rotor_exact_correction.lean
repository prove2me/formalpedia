-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P12.rotor_exact_correction
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T11:43:17.911737+00:00
-- url     : https://prove2.me/submissions/b6cf71e4-0d4d-4d00-939e-a628343f6bd3

import Definitions.hex_98.hex_19.Def_QAlgorithms_Papers_Independent_Intakenext100_P12
noncomputable section

open scoped BigOperators

open MeasureTheory Matrix ComplexConjugate

open QAlgorithms.Papers.Independent.Dependency50.P10 (Phase sigma)

open QAlgorithms
open QAlgorithms.Papers.Independent.Intakenext100.P12


namespace Rotor
open Real Finset
set_option maxHeartbeats 1200000
attribute [local instance] Classical.propDecidable
variable {n r : ℕ}
abbrev Err (n r : ℕ) := {e // e ∈ rotorCell n r}

lemma add (x y : ℝ) : cisPhase x * cisPhase y = cisPhase (x + y) := by
  simp [cisPhase,mul_add,Complex.exp_add]

lemma same (x y : ℝ) : cisPhase x = cisPhase y ↔ ∃ k : ℤ, x = y + 2 * π * k := by
  rw [cisPhase,cisPhase,Complex.exp_eq_exp_iff_exists_int]
  apply exists_congr
  intro k
  constructor
  · intro h
    apply Complex.ofReal_injective
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [h]; push_cast; ring
  · intro h
    rw [h]; push_cast; ring

lemma small (a : ℤ) (h : |(a:ℝ)| < 1) : a = 0 := by
  have u : |a| < 1 := by exact_mod_cast h
  rw [abs_lt] at u
  omega

lemma short (a b : ℤ) (hr : 0 < r) (h : |(a:ℝ) - b| < r)
    (he : a % r = b % r) : a = b := by
  obtain ⟨m,hm⟩ := Int.ModEq.dvd (show b ≡ a [ZMOD (r:ℤ)] from he.symm)
  have eq : (a:ℝ)-b = (r:ℝ)*m := by exact_mod_cast hm
  rw [eq,abs_mul,abs_of_pos (by positivity : (0:ℝ) < r)] at h
  have hz := small m ((mul_lt_mul_iff_right₀ (by positivity : (0:ℝ) < r)).mp
    (by simpa using h : (r:ℝ)*|↑m| < r*1))
  rw [hz,mul_zero] at hm
  omega

def theta (p : Err n r × Fin n) := -(r:ℝ) * p.1.val.1 - 2 * π * p.2.val / n
def eig (p : Err n r × Fin n) : ℂ :=
  (exp ((p.1.val.2 % (r:ℤ) : ℤ):ℝ):ℂ) * cisPhase (theta p)

lemma inj (hn : 0 < n) (hr : 0 < r) : Function.Injective (@eig n r) := by
  rintro ⟨⟨⟨a,b⟩,hab⟩,j⟩ ⟨⟨⟨c,d⟩,hcd⟩,l⟩ h
  change |a| < π / (n*r) ∧ |(b:ℝ)| < r / 2 at hab
  change |c| < π / (n*r) ∧ |(d:ℝ)| < r / 2 at hcd
  simp only [eig,theta] at h
  have v := congrArg norm h
  simp [cisPhase,Complex.norm_exp] at v
  have eb : b = d := short b d hr (by linarith [abs_sub (b:ℝ) (d:ℝ)]) v
  subst d
  have t := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') h
  obtain ⟨k,hk⟩ := (same _ _).mp t
  have hn' : (0:ℝ) < n := by positivity
  have hr' : (0:ℝ) < r := by positivity
  have hp := Real.pi_pos
  have hp' := mul_pos hn' hr'
  have ha := (lt_div_iff₀ hp').mp hab.1
  have hc := (lt_div_iff₀ hp').mp hcd.1
  have eq : 2 * π * (((l.val:ℤ) - j.val - k*n : ℤ):ℝ) = (a-c)*(n*r) := by
    push_cast
    field_simp at hk
    linarith only [hk]
  have bound : |(a-c)*(n*r:ℝ)| < 2 * π := by
    rw [abs_mul,abs_of_pos hp']
    linarith [mul_le_mul_of_nonneg_right (abs_sub a c) hp'.le]
  rw [← eq,abs_mul,abs_of_pos (by positivity : 0 < 2 * π)] at bound
  have zero := small ((l.val:ℤ) - j.val - k*n)
    ((mul_lt_mul_iff_right₀ (by positivity : 0 < 2 * π)).mp (by simpa using bound))
  rw [zero,Int.cast_zero,mul_zero] at eq
  have ac := sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_right hp'.ne')
  subst c
  have ej : l.val = j.val := by
    rcases lt_trichotomy k 0 with u|u|u
    · have g := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) (Int.natCast_nonneg n)
      omega
    · rw [u,zero_mul] at zero; omega
    · have g := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) (Int.natCast_nonneg n)
      omega
  rw [Fin.ext ej]

def shift (r : ℕ) : Module.End ℂ (ℤ → ℂ) where
  toFun ψ L := (exp ((L % (r:ℤ) : ℤ):ℝ):ℂ) * ψ (L+r)
  map_add' _ _ := by funext L; simp [mul_add]
  map_smul' _ _ := by funext L; simp; ring

def mode (p : Err n r × Fin n) (L : ℤ) : ℂ :=
  if (L-p.1.val.2) % (r:ℤ) = 0 then
    cisPhase (-L * p.1.val.1) * ((√n:ℂ)⁻¹ *
      cisPhase (-2 * π * (L-p.1.val.2) * p.2.val / (n*r))) else 0

lemma eigen (hn : 0 < n) (hr : 0 < r) (p : Err n r × Fin n) :
    (shift r).HasEigenvector (eig p) (mode p) := by
  constructor
  · rw [Module.End.mem_eigenspace_iff]
    funext L
    change (exp ((L % (r:ℤ) : ℤ):ℝ):ℂ) * mode p (L+r) = eig p * mode p L
    unfold mode eig theta
    rw [show L + r - p.1.val.2 = (L - p.1.val.2) + r by ring,Int.add_emod_right]
    split_ifs with h
    · rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h]
      push_cast
      have hh : ∀ a b x y z : ℝ, a+b = x+y+z →
          cisPhase a * ((√n:ℂ)⁻¹ * cisPhase b) =
          cisPhase x * (cisPhase y * ((√n:ℂ)⁻¹ * cisPhase z)) := by
        intro a b x y z he
        rw [add_assoc] at he
        rw [mul_left_comm,add,he,← add,← add]
        ring
      conv_rhs => rw [mul_assoc]
      congr 1
      apply hh
      field_simp
      ring
    · simp
  · intro h
    have e := congrFun h p.1.val.2
    have hz : (√n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    simp [mode,cisPhase,Complex.exp_ne_zero,hz] at e

lemma expand (e : Err n r) (c : Fin n → ℂ) :
    rotorError e.val.1 e.val.2 (rotorEncode n r c) =
      ∑ j, c j • mode (e,j) := by
  funext L
  simp only [rotorError,rotorEncode,mode,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Int.cast_sub]
  split_ifs with h
  · simp only [mul_sum]
    apply sum_congr rfl; intros; ring
  · simp

lemma decoder (hn : 0 < n) (hr : 0 < r) :
    ∃ R : (ℤ → ℂ) →ₗ[ℂ] (Err n r → Fin n → ℂ), ∀ (e : Err n r) (c : Fin n → ℂ),
      R (rotorError e.val.1 e.val.2 (rotorEncode n r c)) = fun s => if s = e then c else 0 := by
  have hl := (shift r).eigenvectors_linearIndependent' eig (inj hn hr) mode (eigen hn hr)
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective (Finsupp.linearCombination ℂ (@mode n r))
    (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_finsuppLinearCombination.mp hl))
  have he (i : Err n r × Fin n) : g (mode i) = Finsupp.single i 1 := by
    have h := DFunLike.congr_fun hg (Finsupp.single i 1)
    simpa [LinearMap.comp_apply,Finsupp.linearCombination_single] using h
  let f : (ℤ → ℂ) →ₗ[ℂ] (Err n r → Fin n → ℂ) :=
    LinearMap.pi fun s => LinearMap.pi fun j => (Finsupp.lapply (s,j)).comp g
  refine ⟨f,?_⟩
  intro e c
  rw [expand,map_sum]
  funext s i
  by_cases h : s = e
  · subst s
    simp [f,Finset.sum_apply,he,Finsupp.single_apply]
  · simp [f,Finset.sum_apply,he,h]

lemma cancel (hn : 0 < n) (hr : 0 < r) : Function.Injective (rotorEncode n r) := by
  obtain ⟨R,hR⟩ := decoder hn hr
  let o : Err n r := ⟨(0,0),by
    change |(0:ℝ)| < π / (n*r) ∧ |((0:ℤ):ℝ)| < r/2
    simp only [Int.cast_zero,abs_zero]
    constructor <;> positivity⟩
  intro x y he
  have eq := hR o x
  rw [he,hR] at eq
  simpa using (congrFun eq o).symm

lemma period (hn : 0 < n) (hr : 0 < r) (c : Fin n → ℂ) (L : ℤ) :
    rotorEncode n r c (L - (n*r:ℕ)) = rotorEncode n r c L := by
  unfold rotorEncode
  have hmod : (L - (n*r:ℕ)) % (r:ℤ) = L % r := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    apply Int.emod_eq_zero_of_dvd
    refine ⟨-(n:ℤ),?_⟩
    push_cast; ring
  rw [hmod]
  split
  · congr 1
    apply sum_congr rfl
    intro j _
    congr 1
    apply (same _ _).mpr
    refine ⟨j.val,?_⟩
    push_cast
    field_simp
    ring
  · rfl

lemma support (hr : 0 < r) (ψ : ℤ → ℂ) :
    (∀ L : ℤ, cisPhase (-2 * π * (L : ℝ) / r) * ψ L = ψ L) ↔
      ∀ L : ℤ, L % (r:ℤ) ≠ 0 → ψ L = 0 := by
  have iff (L : ℤ) : cisPhase (-2 * π * (L : ℝ) / r) = 1 ↔ L % (r:ℤ) = 0 := by
    rw [← show cisPhase 0 = 1 by simp [cisPhase],same,← Int.dvd_iff_emod_eq_zero]
    have hp := Real.pi_pos
    constructor
    · rintro ⟨k,hk⟩
      refine ⟨-k,?_⟩
      field_simp at hk
      apply Int.cast_injective (α:=ℝ)
      push_cast
      nlinarith
    · rintro ⟨k,rfl⟩
      refine ⟨-k,?_⟩
      push_cast
      field_simp
      ring
  constructor
  · intro h L hl
    by_contra hne
    exact hl ((iff L).mp (mul_right_cancel₀ hne ((h L).trans (one_mul _).symm)))
  · intro h L
    by_cases hL : L % (r:ℤ) = 0
    · rw [(iff L).mpr hL,one_mul]
    · rw [h _ hL,mul_zero]

lemma unique (hn : 0 < n) (hr : 0 < r) (ψ φ : ℤ → ℂ)
    (hu : IsRotorStabilized n r ψ) (hv : IsRotorStabilized n r φ)
    (h : ∀ i : Fin n, ψ ((i.val:ℤ)*r) = φ ((i.val:ℤ)*r)) : ψ = φ := by
  have rep (f : ℤ → ℂ) (hf : IsRotorStabilized n r f) (k : ℤ) :
      f (k*r) = f ((k % (n:ℤ))*r) := by
    have hp : Function.Periodic f ((n*r:ℕ):ℤ) := fun x => by
      simpa using (hf.1 (x + (n*r:ℕ))).symm
    have hh := hp.zsmul (k / n) ((k % (n:ℤ))*r)
    rw [zsmul_eq_mul,Int.cast_id,show (k % (n:ℤ))*r + k / n * ((n*r:ℕ):ℤ) = k*r by
      push_cast
      linear_combination (r:ℤ) * (Int.emod_add_mul_ediv k n)] at hh
    exact hh
  funext L
  by_cases e : L % (r:ℤ) = 0
  · obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero e
    rw [hk,mul_comm,rep ψ hu,rep φ hv]
    have h0 := Int.emod_nonneg k (by positivity : (n:ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos k (by positivity : (0:ℤ) < n)
    simpa [Int.toNat_of_nonneg h0] using h ⟨(k % (n:ℤ)).toNat, by omega⟩
  · rw [(support hr ψ).mp hu.2 L e,(support hr φ).mp hv.2 L e]

lemma stable (hn : 0 < n) (hr : 0 < r) (c : Fin n → ℂ) :
    IsRotorStabilized n r (rotorEncode n r c) := by
  exact ⟨period hn hr c,(support hr _).mpr (fun L e => by simp [rotorEncode,e])⟩

lemma image (hn : 0 < n) (hr : 0 < r) (ψ : ℤ → ℂ) :
    IsRotorStabilized n r ψ ↔ ∃ c, rotorEncode n r c = ψ := by
  refine ⟨fun h => ?_,by rintro ⟨c,rfl⟩; exact stable hn hr c⟩
  let f : Module.End ℂ (Fin n → ℂ) :=
    { toFun := fun c i => rotorEncode n r c ((i.val:ℤ)*r)
      map_add' := by
        intro x y; funext i
        simp [rotorEncode,add_mul,sum_add_distrib,mul_add]
      map_smul' := by
        intro x c; funext i
        simp [rotorEncode,mul_assoc,← mul_sum]
        ring }
  have hi : Function.Injective f := by
    intro c d he
    exact cancel hn hr (unique hn hr _ _ (stable hn hr c) (stable hn hr d) (congrFun he))
  obtain ⟨c,hc⟩ := LinearMap.surjective_of_injective hi (fun i => ψ ((i.val:ℤ)*r))
  exact ⟨c,unique hn hr _ _ (stable hn hr c) h (congrFun hc)⟩

lemma bounded (n r : ℕ) (c : Fin n → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℤ, ‖rotorEncode n r c L‖ ≤ C := by
  refine ⟨‖(√n:ℂ)⁻¹‖ * ∑ i, ‖c i‖,by positivity,?_⟩
  intro L
  unfold rotorEncode
  split
  · rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_sum_le _ _).trans
    have hu (t : ℝ) : ‖cisPhase t‖ = 1 := by simp [cisPhase,Complex.norm_exp]
    simp [hu]
  · rw [norm_zero]; positivity

lemma logical (hn : 0 < n) (hr : 0 < r) (c : Fin n → ℂ) :
    rotorError (2 * π / (n * r)) 0 (rotorEncode n r c) =
        rotorEncode n r (logicalCycle n c) ∧
      rotorError 0 r (rotorEncode n r c) = rotorEncode n r (logicalClock n c) := by
  constructor
  · funext L
    simp only [rotorError,sub_zero,rotorEncode,logicalCycle]
    split_ifs with h
    · obtain ⟨m,rfl⟩ := Int.dvd_of_emod_eq_zero h
      rw [mul_left_comm]
      congr 1
      simp only [sum_mul,mul_sum]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      let j : Fin n := ⟨(i.val+1)%n,Nat.mod_lt _ hn⟩
      have iff (a : Fin n) : a.val = (i.val+1)%n ↔ a = j := ⟨fun h => Fin.ext h,by rintro rfl; rfl⟩
      simp only [iff,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
      rw [mul_left_comm,add]
      congr 1
      apply (same _ _).mpr
      refine ⟨-m * (((i.val+1)/n:ℕ):ℤ),?_⟩
      have he : (j.val:ℝ) + n * (↑((i.val+1)/n:ℕ):ℝ) = i.val + 1 := by
        exact_mod_cast Nat.mod_add_div (i.val+1) n
      simp only [Int.cast_mul,Int.cast_neg,Int.cast_natCast]
      field_simp
      rw [show (j.val:ℝ) = i.val + 1 - n * (↑((i.val+1)/n:ℕ):ℝ) by linarith only [he]]
      ring
    · rw [mul_zero]
  · funext L
    have hmod : (L - r) % (r:ℤ) = L % r := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
      simp
    simp only [rotorError,rotorEncode,hmod,mul_zero,show cisPhase 0 = 1 by simp [cisPhase],one_mul]
    split
    · congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [logicalClock,mul_comm _ (c j),mul_assoc (c j),add]
      congr 2
      push_cast
      field_simp
      ring
    · rfl
end Rotor

theorem solution (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    Function.Injective (rotorEncode n r) ∧
    (∀ psi : ℤ → ℂ, IsRotorStabilized n r psi ↔ ∃ c, rotorEncode n r c = psi) ∧
    (∀ c : Fin n → ℂ, ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℤ, ‖rotorEncode n r c L‖ ≤ C) ∧
    (∀ c : Fin n → ℂ,
      rotorError (2 * Real.pi / (n * r)) 0 (rotorEncode n r c) =
        rotorEncode n r (logicalCycle n c) ∧
      rotorError 0 r (rotorEncode n r c) = rotorEncode n r (logicalClock n c)) ∧
    (∃ R : (ℤ → ℂ) →ₗ[ℂ] ({e // e ∈ rotorCell n r} → Fin n → ℂ),
      ∀ (e : {e // e ∈ rotorCell n r}) (c : Fin n → ℂ),
        R (rotorError e.val.1 e.val.2 (rotorEncode n r c)) = fun s => if s = e then c else 0) := by
  exact ⟨Rotor.cancel hn hr,Rotor.image hn hr,Rotor.bounded n r,
    Rotor.logical hn hr,Rotor.decoder hn hr⟩

end
