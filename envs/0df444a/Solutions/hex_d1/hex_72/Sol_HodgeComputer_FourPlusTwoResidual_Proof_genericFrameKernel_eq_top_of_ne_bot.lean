-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.genericFrameKernel_eq_top_of_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:06:38.407946+00:00
-- url     : https://prove2.me/submissions/43539e72-4b2b-4d91-9711-fd6d26c41687

import Definitions.hex_c2.hex_bf.Def_HodgeComputerFPT_ArithmeticSimplicity_Spread
import Theorems.hex_8e.hex_7a.Thm_HodgeComputer_FourPlusTwoResidual_Proof_arithmeticSimplicity_finite_model
import Mathlib.NumberTheory.LSeries.PrimesInAP

set_option autoImplicit false

noncomputable section

namespace FptArithmeticSimplicity

open MvPolynomial Matrix FptMonomials FptStrictGrowth FptSymbols FptFermatPcurv FptJacobianFrame
open scoped BigOperators

private theorem finite_connection_model {K : Type*} [Field K] [CharZero K]
    {s κ m n : Type*} [Fintype s] [Fintype κ] [Fintype m] [Fintype n]
    (d : MvPolynomial (Fin 44) K) (P : Matrix Label s (Localization.Away d))
    (B : Fin 44 → Matrix Label Label (Localization.Away d))
    (C : Fin 44 → Matrix s s (Localization.Away d))
    (hP : ∀ e, P.map (parameterPartial d e) = P * C e - B e * P)
    (hB : ∀ e v, vectorRealize (openEquation d)
      (fun i => parameterPartial d e (v i) + (B e).mulVec v i) =
        connection (parameterPartial d e) (openEquation d) (vectorRealize (openEquation d) v))
    (M : κ → Matrix m n K) :
    ∃ S : Subalgebra ℤ K, Algebra.FiniteType ℤ S ∧
      ∃ (dS : MvPolynomial (Fin 44) S) (hdS : MvPolynomial.map S.val.toRingHom dS = d)
        (PS : Matrix Label s (Localization.Away dS))
        (BS : Fin 44 → Matrix Label Label (Localization.Away dS))
        (CS : Fin 44 → Matrix s s (Localization.Away dS)),
        PS.map (coefficientOpenMap S.val.toRingHom dS d hdS) = P ∧
        (∀ e, (BS e).map (coefficientOpenMap S.val.toRingHom dS d hdS) = B e) ∧
        (∀ e, (CS e).map (coefficientOpenMap S.val.toRingHom dS d hdS) = C e) ∧
        (∀ e, PS.map (parameterPartial dS e) = PS * CS e - BS e * PS) ∧
        ∃ wS : Fin 44 × Label → RelationWitness (Localization.Away dS),
          (∀ e j, relationMap (openEquation dS) (wS (e, j)) =
            connectionDefect (parameterPartial dS e) (openEquation dS) (BS e) j) ∧
          ∃ Q : κ → Matrix m n S,
            (∀ i, (Q i).map S.val.toRingHom = M i) ∧
            ∃ bad : Finset Nat.Primes, ∀ p : Nat.Primes, p ∉ bad →
              ∀ (L : Type*) [Field L] [IsAlgClosed L] [CharP L (p : ℕ)],
                ∃ ρ : S →+* L, ∀ i, ((Q i).map ρ).rank = (M i).rank :=
  HodgeComputer.FourPlusTwoResidual.Proof.arithmeticSimplicity_finite_model d P B C hP hB M

section PrimeSpecializationAndAssembly

private theorem exists_good_prime (bad : Finset Nat.Primes) (a : ℕ) (ha : a.Coprime 6) :
    ∃ p : Nat.Primes, p ∉ bad ∧ 6 < (p : ℕ) ∧ (p : ℕ) ≡ a [MOD 6] := by
  classical
  obtain ⟨p, hp, hprime, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (max 6 (bad.sup fun q => (q : ℕ))) (by decide : 6 ≠ 0) ha
  have hnot : (⟨p, hprime⟩ : Nat.Primes) ∉ bad := by
    intro hin
    have hle : p ≤ bad.sup (fun q => (q : ℕ)) :=
      Finset.le_sup (f := fun q : Nat.Primes => (q : ℕ)) hin
    exact (not_le_of_gt hp) (hle.trans (le_max_right _ _))
  exact ⟨⟨p, hprime⟩, hnot, (le_max_left _ _).trans_lt hp, hmod⟩

private theorem six_neZero (R : Type*) [Semiring R] (p : ℕ) [CharP R p] (hp : 6 < p) :
    NeZero (6 : R) := by
  constructor
  intro h
  have hdiv : p ∣ 6 := (CharP.cast_eq_zero_iff R p 6).mp h
  exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide : 0 < 6) hdiv)

private def fermatMap {K : Type*} [Field K] (d : MvPolynomial (Fin 44) K)
    (hd : integerEvaluation K fermatPoint d = 1) : Localization.Away d →+* K :=
  localizedIntegerEvaluation d fermatPoint hd

private theorem fermatMap_equation {K : Type*} [Field K] (d : MvPolynomial (Fin 44) K)
    (hd : integerEvaluation K fermatPoint d = 1) :
    MvPolynomial.map (fermatMap d hd) (openEquation d) = fermatH K := by
  have he : (fermatMap d hd).comp
      (algebraMap (MvPolynomial (Fin 44) K) (Localization.Away d)) =
      integerEvaluation K fermatPoint := by
    apply RingHom.ext
    intro p
    exact localizedIntegerEvaluation_algebraMap d fermatPoint hd p
  rw [openEquation, MvPolynomial.map_map, he]
  exact map_universalH_fermat K

private theorem localization_charP {K : Type*} [Field K] (d : MvPolynomial (Fin 44) K)
    (hd : integerEvaluation K fermatPoint d = 1) (p : ℕ) [CharP K p] :
    CharP (Localization.Away d) p := by
  have : Nontrivial (Localization.Away d) := ⟨⟨0, 1, fun h => zero_ne_one (by
    simpa only [map_zero, map_one] using congrArg (fermatMap d hd) h)⟩⟩
  exact charP_of_injective_algebraMap (algebraMap K (Localization.Away d)).injective p

private def atFermat {R K : Type*} [CommRing R] [Field K]
    (H : MvPolynomial (Fin 4) R) (ρ : R →+* K) (hH : MvPolynomial.map ρ H = fermatH K) :
    Symbols R H →ₛₗ[ρ] Symbols K (fermatH K) :=
  (Submodule.quotEquivOfEq (relations K _) (relations K _)
    (congrArg (relations K) hH)).toLinearMap.comp (specialize ρ H)

private theorem atFermat_symbol {R K : Type*} [CommRing R] [Field K]
    (H : MvPolynomial (Fin 4) R) (ρ : R →+* K) (hH : MvPolynomial.map ρ H = fermatH K)
    (k : ℕ) (P : MvPolynomial (Fin 4) R) :
    atFermat H ρ hH (symbol R H k P) = symbol K (fermatH K) k (MvPolynomial.map ρ P) := by
  unfold atFermat
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, specialize_symbol]
  exact Submodule.quotEquivOfEq_mk (relations K _) (relations K _)
    (congrArg (relations K) hH) (Finsupp.single k (MvPolynomial.map ρ P))

private theorem atFermat_basisSymbol {R K : Type*} [CommRing R] [Field K]
    (H : MvPolynomial (Fin 4) R) (ρ : R →+* K) (hH : MvPolynomial.map ρ H = fermatH K)
    (s : Label) :
    atFermat H ρ hH (basisSymbol H s) = basisSymbol (fermatH K) s := by
  rw [basisSymbol, atFermat_symbol, mon_map, basisSymbol]

private theorem atFermat_coordinates {R K : Type*} [CommRing R] [Field K] [NeZero (6 : K)]
    (H : MvPolynomial (Fin 4) R) (ρ : R →+* K) (hH : MvPolynomial.map ρ H = fermatH K)
    (v : Label → R) (u : Label) :
    normalForm K u (atFermat H ρ hH (vectorRealize H v)) = ρ (v u) := by
  classical
  rw [vectorRealize_apply]
  simp only [map_sum, map_smulₛₗ, atFermat_basisSymbol, normalForm_basisSymbol,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

private theorem vectorRealize_iterate {R : Type*} [CommRing R] [Algebra ℤ R]
    (D : Derivation ℤ R R) (H : MvPolynomial (Fin 4) R) (B : Matrix Label Label R)
    (hB : ∀ v, vectorRealize H (matrixConnection D B v) = connection D H (vectorRealize H v))
    (n : ℕ) (v : Label → R) :
    vectorRealize H ((matrixConnection D B)^[n] v) = (connection D H)^[n] (vectorRealize H v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', hB, ih, Function.iterate_succ_apply']

private theorem iterate_basis_coordinate {K : Type*} [Field K] [NeZero (6 : K)]
    (p : ℕ) [Fact p.Prime] [NeZero (6 : ZMod p)] (ι : ZMod p →+* K)
    (d : MvPolynomial (Fin 44) K) (ρ : Localization.Away d →+* K)
    (hH : MvPolynomial.map ρ (openEquation d) = fermatH K)
    (m : Fin 36) (s u : Label) :
    normalForm K u (atFermat (openEquation d) ρ hH
      ((connection (parameterPartial d (tangentIdx m)) (openEquation d))^[p]
        (basisSymbol (openEquation d) s))) = pcurvMatrix ι m u s := by
  have hvel : coefficientDerivation (parameterPartial d (tangentIdx m)) (openEquation d) =
      mon (Localization.Away d) (E36 m) := by
    rw [openEquation_velocity, E44_tangentIdx]
  rw [basisSymbol, connection_iterate_monomial _ _ (E36 m) hvel (labelPole s) (labelTuple s) p,
    map_smulₛₗ, atFermat_symbol, mon_map]
  simp only [map_pow, map_neg, map_one]
  exact normalForm_pcurv_monomial K ι m u s (labelPole s + p)

private theorem primeMatrix_atFermat {K : Type*} [Field K] [NeZero (6 : K)]
    (p : ℕ) [Fact p.Prime] [NeZero (6 : ZMod p)] (ι : ZMod p →+* K)
    (d : MvPolynomial (Fin 44) K) [CharP (Localization.Away d) p]
    (ρ : Localization.Away d →+* K)
    (hH : MvPolynomial.map ρ (openEquation d) = fermatH K)
    (m : Fin 36) (B : Matrix Label Label (Localization.Away d))
    (hB : ∀ v, vectorRealize (openEquation d)
      (matrixConnection (parameterPartial d (tangentIdx m)) B v) =
        connection (parameterPartial d (tangentIdx m)) (openEquation d)
          (vectorRealize (openEquation d) v))
    (hD : ∀ a, (parameterPartial d (tangentIdx m))^[p] a = 0) :
    (primeMatrix (parameterPartial d (tangentIdx m)) B p (Fact.out : p.Prime) hD).map ρ =
      pcurvMatrix ι m := by
  classical
  ext u s
  change ρ (primeMatrix (parameterPartial d (tangentIdx m)) B p (Fact.out : p.Prime) hD u s) = _
  have hsingle : vectorRealize (openEquation d)
      (Pi.single (M := fun _ => Localization.Away d) s 1) =
      basisSymbol (openEquation d) s := by
    rw [vectorRealize_apply, Finset.sum_eq_single s]
    · simp
    · intro b _ hne; simp [Pi.single_eq_of_ne hne]
    · simp
  calc
    _ = normalForm K u (atFermat (openEquation d) ρ hH
        (vectorRealize (openEquation d)
          ((primeMatrix (parameterPartial d (tangentIdx m)) B p (Fact.out : p.Prime) hD).mulVec
            (Pi.single (M := fun _ => Localization.Away d) s 1)))) := by
      rw [atFermat_coordinates, Matrix.mulVec_single_one]
      rfl
    _ = normalForm K u (atFermat (openEquation d) ρ hH
        ((connection (parameterPartial d (tangentIdx m)) (openEquation d))^[p]
          (basisSymbol (openEquation d) s))) := by
      rw [primeMatrix_mulVec, vectorRealize_iterate _ _ B hB, hsingle]
    _ = _ := iterate_basis_coordinate p ι d ρ hH m s u

private theorem model_prime_stable {A K s : Type*}
    [CommRing A] [Field K] [Fintype s] [NeZero (6 : K)]
    (p : ℕ) [Fact p.Prime] [CharP K p] [NeZero (6 : ZMod p)]
    (ι : ZMod p →+* K) (θ : A →+* K)
    (d : MvPolynomial (Fin 44) A) (hd : integerEvaluation A fermatPoint d = 1)
    (P : Matrix Label s (Localization.Away d))
    (B : Fin 44 → Matrix Label Label (Localization.Away d))
    (C : Fin 44 → Matrix s s (Localization.Away d))
    (hP : ∀ e, P.map (parameterPartial d e) = P * C e - B e * P)
    (w : Fin 44 × Label → RelationWitness (Localization.Away d))
    (hw : ∀ e j, relationMap (openEquation d) (w (e, j)) =
      connectionDefect (parameterPartial d e) (openEquation d) (B e) j)
    (m : Fin 36) (v : Label → K)
    (hv : v ∈ LinearMap.range
      ((P.map (localizedIntegerEvaluation d fermatPoint hd)).map θ).mulVecLin) :
    (pcurvMatrix ι m).mulVec v ∈ LinearMap.range
      ((P.map (localizedIntegerEvaluation d fermatPoint hd)).map θ).mulVecLin := by
  classical
  let dK := MvPolynomial.map θ d
  have hdK : integerEvaluation K fermatPoint dK = 1 := by
    rw [integerEvaluation_map, hd, map_one]
  let φ := coefficientOpenMap θ d dK rfl
  let ε := fermatMap dK hdK
  have : CharP (Localization.Away dK) p := localization_charP dK hdK p
  have hpoint : (P.map φ).map ε =
      (P.map (localizedIntegerEvaluation d fermatPoint hd)).map θ := by
    ext i j
    exact coefficientOpenMap_integerEvaluation θ d dK rfl fermatPoint hd hdK (P i j)
  have hB' := open_frame_connection_map θ d dK rfl (tangentIdx m)
    (B (tangentIdx m)) (fun j => w (tangentIdx m, j)) (hw (tangentIdx m))
  have hP' := connection_identity_map θ d dK rfl (tangentIdx m)
    P (B (tangentIdx m)) (C (tangentIdx m)) (hP (tangentIdx m))
  have hD : ∀ a, (parameterPartial dK (tangentIdx m))^[p] a = 0 :=
    localizedPartial_prime_zero (Submonoid.powers dK) (tangentIdx m)
      (parameterPartial dK (tangentIdx m)) (parameterPartial_algebraMap dK (tangentIdx m))
      p (Fact.out : p.Prime)
  have hv' : v ∈ LinearMap.range ((P.map φ).map ε).mulVecLin := by rw [hpoint]; exact hv
  have h := primeMatrix_specialized_range_stable (parameterPartial dK (tangentIdx m))
    ((B (tangentIdx m)).map φ) (P.map φ)
    (matrixConnection_range_stable _ _ _ ((C (tangentIdx m)).map φ) hP')
    p (Fact.out : p.Prime) hD ε v hv'
  rw [primeMatrix_atFermat p ι dK ε (fermatMap_equation dK hdK) m
    ((B (tangentIdx m)).map φ) hB' hD, hpoint] at h
  exact h

private theorem rank_specialization_le {n s : Type*} [Fintype n] [Fintype s]
    (P : Matrix n s OpenCoefficients)
    (B : Fin 44 → Matrix n n OpenCoefficients)
    (C : Fin 44 → Matrix s s OpenCoefficients)
    (h : ∀ e, P.map (openPartial e) = P * C e - B e * P)
    {L₁ L₂ : Type*} [Field L₁] [Field L₂]
    (ρ : OpenCoefficients →+* L₁) (τ : OpenCoefficients →+* L₂) :
    (P.map ρ).rank ≤ (P.map τ).rank := by
  classical
  obtain ⟨I, J, _, hdet, _⟩ := exists_rank_witness (P.map ρ)
  apply rank_specialize_ge P (P.map ρ).rank
    (minorIdeal_eq_top openPartial differential_ideal_eq_top P B C h (P.map ρ).rank ⟨I, J, ?_⟩) τ
  intro hz
  apply hdet
  have hd : ((P.map ρ).submatrix I J).det = ρ (P.submatrix I J).det :=
    (ρ.map_det (P.submatrix I J)).symm
  rw [hd, hz, map_zero]

private theorem rank_fermat_eq_generic {n s : Type*} [Fintype n] [Fintype s]
    (P : Matrix n s OpenCoefficients)
    (B : Fin 44 → Matrix n n OpenCoefficients)
    (C : Fin 44 → Matrix s s OpenCoefficients)
    (h : ∀ e, P.map (openPartial e) = P * C e - B e * P) :
    (P.map fermatEvaluation).rank = (P.map toGeneric).rank :=
  le_antisymm
    (rank_specialization_le P B C h fermatEvaluation toGeneric.toRingHom)
    (rank_specialization_le P B C h toGeneric.toRingHom fermatEvaluation)

private theorem exists_regularFrameKernel_generators_with_rank :
    ∃ (s : ℕ) (P : Matrix Label (Fin s) OpenCoefficients)
      (C : Fin 44 → Matrix (Fin s) (Fin s) OpenCoefficients),
      LinearMap.range P.mulVecLin = regularFrameKernel ∧
      LinearMap.range (P.map toGeneric).mulVecLin = genericFrameKernel ∧
      (∀ e, P.map (openPartial e) = P * C e - regularConnection e * P) ∧
      (P.map fermatEvaluation).rank = Module.finrank GenericField genericFrameKernel := by
  have : IsNoetherianRing OpenCoefficients :=
    IsLocalization.isNoetherianRing (Submonoid.powers denominator) OpenCoefficients inferInstance
  obtain ⟨s, P, C, hP, hC⟩ :=
    exists_noetherian_generator_connections openPartial regularConnection
      regularFrameKernel regularFrameKernel_stable
  have hgen : LinearMap.range (P.map toGeneric).mulVecLin = genericFrameKernel :=
    mapped_generator_range genericFrameKernel P hP
  refine ⟨s, P, C, hP, hgen, hC, ?_⟩
  calc
    (P.map fermatEvaluation).rank = (P.map toGeneric).rank :=
      rank_fermat_eq_generic P regularConnection C hC
    _ = Module.finrank GenericField genericFrameKernel := by
      change Module.finrank GenericField (LinearMap.range (P.map toGeneric).mulVecLin) = _
      rw [hgen]

private theorem rankProfileMatrices_of_injective_model {A B s : Type*} [CommRing A] [CommRing B]
    (θ : A →+* B) (hθ : Function.Injective θ)
    (Q : Fin 3 → Matrix Label s A) (P : Matrix Label s B)
    (hQ : ∀ i, (Q i).map θ = rankProfileMatrices P i) :
    Q = rankProfileMatrices (Q 0) := by
  have hzero : (Q 0).map θ = P := by simpa [rankProfileMatrices] using hQ 0
  funext i
  have he : (Q i).map θ = (rankProfileMatrices (Q 0) i).map θ := by
    rw [hQ i, rankProfileMatrices_map, hzero]
  ext u j
  exact hθ (congrArg (fun M : Matrix Label s B => M u j) he)

private theorem parameterPartial_denominator_eq (e : Fin 44) (x : OpenCoefficients) :
    parameterPartial denominator e x = openPartial e x :=
  derivation_commutes_of_algebraMap (Submonoid.powers denominator)
    (openPartial e) (parameterPartial denominator e) (RingHom.id _)
    (fun p => by
      change parameterPartial denominator e (toOpen p) = openPartial e (toOpen p)
      rw [parameterPartial_algebraMap, openPartial_toOpen]) x

private theorem connection_congr_deriv {R : Type*} [CommRing R] [Algebra ℤ R]
    (D₁ D₂ : Derivation ℤ R R) (hD : ∀ a, D₁ a = D₂ a)
    (H : MvPolynomial (Fin 4) R) (x : Symbols R H) :
    connection D₁ H x = connection D₂ H x := by
  have hcoeff : ∀ P : MvPolynomial (Fin 4) R,
      coefficientDerivation D₁ P = coefficientDerivation D₂ P := fun P => by
    ext m; simp only [coefficientDerivation_coeff, hD]
  refine Submodule.Quotient.induction_on _ x fun p => ?_
  induction p using Finsupp.induction_linear with
  | zero =>
    change connection D₁ H 0 = connection D₂ H 0
    rw [map_zero, map_zero]
  | add p q hp hq =>
    change connection D₁ H (Submodule.Quotient.mk p + Submodule.Quotient.mk q) =
      connection D₂ H (Submodule.Quotient.mk p + Submodule.Quotient.mk q)
    rw [map_add, map_add, hp, hq]
  | single k P =>
    change connection D₁ H (symbol R H k P) = connection D₂ H (symbol R H k P)
    rw [connection_symbol, connection_symbol, hcoeff P, hcoeff H]

/-- **Generic Frame Kernel Dichotomy:** `FptSymbols.genericFrameKernel` is either `⊥` or `⊤`
in the 48-dimensional generic twisted de Rham frame `Label → GenericField`. -/
theorem genericFrameKernel_eq_bot_or_top :
    genericFrameKernel = ⊥ ∨ genericFrameKernel = ⊤ := by
  classical
  obtain ⟨s, P, C, _, _, hC, hrank⟩ := exists_regularFrameKernel_generators_with_rank
  let d := denominator
  let B := regularConnection
  have hP : ∀ e, P.map (parameterPartial d e) = P * C e - B e * P := fun e => by
    have hmap : P.map (parameterPartial d e) = P.map (openPartial e) := by
      ext i j; exact parameterPartial_denominator_eq e (P i j)
    rw [hmap]
    exact hC e
  have hB : ∀ e v, vectorRealize (openEquation d)
      (fun i => parameterPartial d e (v i) + (B e).mulVec v i) =
        connection (parameterPartial d e) (openEquation d) (vectorRealize (openEquation d) v) := by
    intro e v
    have harg : (fun i => parameterPartial d e (v i) + (B e).mulVec v i) =
        (fun i => openPartial e (v i) + (B e).mulVec v i) := by
      funext i; rw [parameterPartial_denominator_eq]
    rw [harg, connection_congr_deriv (parameterPartial d e) (openPartial e)
      (parameterPartial_denominator_eq e)]
    exact regularConnection_spec e v
  let M := rankProfileMatrices (P.map fermatEvaluation)
  obtain ⟨S, _, dS, hdS, PS, BS, CS, hPS, _, _, hPC, wS, hwS, Q, hQ, bad, hbad⟩ :=
    finite_connection_model d P B C hP hB M
  have hdC : integerEvaluation ℂ fermatPoint d = 1 := fermat_denominator
  have hdS0 : integerEvaluation S fermatPoint dS = 1 :=
    integerEvaluation_eq_one_of_map S.val.toRingHom Subtype.val_injective dS d hdS fermatPoint hdC
  have hferm_eq : localizedIntegerEvaluation d fermatPoint hdC = fermatEvaluation := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro p
    change localizedIntegerEvaluation d fermatPoint hdC (toOpen p) = fermatEvaluation (toOpen p)
    rw [localizedIntegerEvaluation_algebraMap, fermatEvaluation_toOpen]
    rfl
  have hPS0 : PS.map (localizedIntegerEvaluation dS fermatPoint hdS0) = Q 0 := by
    apply integerEvaluation_matrix_identify S.val.toRingHom Subtype.val_injective
      dS d hdS fermatPoint hdS0 hdC PS (Q 0)
    rw [hPS, hferm_eq]
    exact hQ 0
  have hQproj : Q = rankProfileMatrices (Q 0) :=
    rankProfileMatrices_of_injective_model S.val.toRingHom Subtype.val_injective Q
      (P.map fermatEvaluation) hQ
  obtain ⟨p, hpbad, hp, hpsplit⟩ := exists_good_prime bad 1 (by decide)
  obtain ⟨q, hqbad, hq, hqinert⟩ := exists_good_prime bad 5 (by decide)
  have : Fact (p : ℕ).Prime := ⟨p.property⟩
  have : Fact (q : ℕ).Prime := ⟨q.property⟩
  let L := AlgebraicClosure (ZMod (p : ℕ))
  let L' := AlgebraicClosure (ZMod (q : ℕ))
  have : CharP L (p : ℕ) :=
    charP_of_injective_algebraMap (algebraMap (ZMod (p : ℕ)) L).injective (p : ℕ)
  have : CharP L' (q : ℕ) :=
    charP_of_injective_algebraMap (algebraMap (ZMod (q : ℕ)) L').injective (q : ℕ)
  have : NeZero (6 : ZMod (p : ℕ)) := six_neZero _ (p : ℕ) hp
  have : NeZero (6 : ZMod (q : ℕ)) := six_neZero _ (q : ℕ) hq
  have : NeZero (6 : L) := six_neZero L (p : ℕ) hp
  have : NeZero (6 : L') := six_neZero L' (q : ℕ) hq
  obtain ⟨θ, hθ⟩ := hbad p hpbad L
  obtain ⟨θ', hθ'⟩ := hbad q hqbad L'
  let ι : ZMod (p : ℕ) →+* L := algebraMap _ _
  let κ : ZMod (q : ℕ) →+* L' := algebraMap _ _
  have hstable : ∀ m v, v ∈ LinearMap.range ((Q 0).map θ).mulVecLin →
      (pcurvMatrix ι m).mulVec v ∈ LinearMap.range ((Q 0).map θ).mulVecLin := by
    intro m v hv
    rw [← hPS0] at hv ⊢
    exact model_prime_stable (p : ℕ) ι θ dS hdS0 PS BS CS hPC wS hwS m v hv
  have hstable' : ∀ m v, v ∈ LinearMap.range ((Q 0).map θ').mulVecLin →
      (pcurvMatrix κ m).mulVec v ∈ LinearMap.range ((Q 0).map θ').mulVecLin := by
    intro m v hv
    rw [← hPS0] at hv ⊢
    exact model_prime_stable (q : ℕ) κ θ' dS hdS0 PS BS CS hPC wS hwS m v hv
  have hprofile : rankProfile L (subspace ((Q 0).map θ)) =
      rankProfile L' (subspace ((Q 0).map θ')) := by
    apply rankProfile_specializations_eq (Q 0) θ θ'
    intro i
    rw [← congrFun hQproj i]
    exact (hθ i).trans (hθ' i).symm
  have hdim : Module.finrank L (subspace ((Q 0).map θ)) =
      Module.finrank GenericField genericFrameKernel := by
    rw [subspace_finrank, hθ 0]
    exact hrank
  obtain (hzero | hfull) := opposite_prime_dichotomy ι κ hp hpsplit hq hqinert
    (LinearMap.range ((Q 0).map θ).mulVecLin) (LinearMap.range ((Q 0).map θ').mulVecLin)
    hstable hstable' hprofile
  · left
    apply Submodule.finrank_eq_zero.mp
    rw [← hdim, subspace, hzero.1]
    simp
  · right
    apply Submodule.eq_top_of_finrank_eq
    rw [← hdim]
    change Module.finrank L (subspace ((Q 0).map θ)) =
      Module.finrank GenericField (Label → GenericField)
    rw [subspace, hfull.1]
    simp [FptStrictGrowth.Total, Upper, Lower, Label, Module.finrank_prod]

/-- Nonvanishing of `genericFrameKernel` forces `genericFrameKernel = ⊤`. -/
theorem genericFrameKernel_eq_top_of_ne_bot (h : genericFrameKernel ≠ ⊥) :
    genericFrameKernel = ⊤ :=
  genericFrameKernel_eq_bot_or_top.resolve_left h

end PrimeSpecializationAndAssembly

end FptArithmeticSimplicity

end

theorem solution (h : FptSymbols.genericFrameKernel ≠ ⊥) :
    FptSymbols.genericFrameKernel = ⊤ :=
  FptArithmeticSimplicity.genericFrameKernel_eq_top_of_ne_bot h
