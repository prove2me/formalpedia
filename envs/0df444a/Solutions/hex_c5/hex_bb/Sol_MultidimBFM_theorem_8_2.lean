-- Prove2me | solution 1 for MultidimBFM.theorem_8_2
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:59:17.198147+00:00
-- url     : https://prove2.me/submissions/bb39686e-3f3a-4afe-a27d-982b6a77b484

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs
open MultidimBFM
open SantaClausNSW.MaxMin

theorem solution : ¬ ((∃ Cst : ℝ, 0 < Cst ∧ ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k)
      (C : Fin k → Set (CostFn n)), IsCostClass owner C → ∀ (v : Finset (Fin n) → ℝ),
      IsValuation v → CompDesignBFM.IsXOS v → ∀ (B : ℝ), 0 < B → NoOverbidding owner C B →
      ∀ (estar : Fin n), IsTopItem v estar →
      ∀ (xsel : Split k → ℕ → Profile n k → Finset (Fin n) → ℝ), IsM1Sel8 owner C v B estar xsel →
      ∃ pay : Profile n k → Finset (Fin n) → Fin k → ℝ,
        (LotteryMech.mk (m1Prob owner v B estar xsel) pay).IsBFInExpectation owner C B ∧
        ∀ c, InClass C c →
          optAlg owner v B c ≤ Cst * (1 + Real.log (zeta owner)) *
            (LotteryMech.mk (m1Prob owner v B estar xsel) pay).expValue v c) ∧
    (∀ γ : ℝ, 1 ≤ γ → ∃ Cst : ℝ, 0 < Cst ∧ ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k)
      (C : Fin k → Set (CostFn n)), IsCostClass owner C → (∀ i, ∀ ci ∈ C i, IsSuperadditive ci) →
      ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v →
      ∀ (B : ℝ), 0 < B → NoOverbidding owner C B → ∀ (estar : Fin n), IsTopItem v estar →
      ∀ (knap : Split k → Profile n k → ℝ), IsKnapApprox owner C v B γ knap →
      ∀ (sel : Split k → ℕ → Profile n k → Finset (Fin n)), IsM2Sel8 owner C v B estar knap sel →
      ∃ pay : Split k × Fin (m2Levels owner γ + 1) × Bool → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (m2Prob owner γ) (m2Alloc owner v γ estar knap sel)
            pay).IsUniversallyBF owner C B ∧
        ∀ c, InClass C c →
          optAlg owner v B c ≤ Cst * (1 + Real.log (zeta owner)) *
            (FinMixMech.ofRules (m2Prob owner γ) (m2Alloc owner v γ estar knap sel)
              pay).expValue v c) ∧
    (∃ Cst : ℝ, 0 < Cst ∧ ∃ P : Program, ∃ p : Polynomial ℕ,
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k)
      (C : Fin k → Set (CostFn n)), IsCostClass owner C → ∀ (v : Finset (Fin n) → ℝ),
      IsValuation v → CompDesignBFM.IsXOS v → ∀ (B : ℚ), 0 < B → NoOverbidding owner C (B : ℝ) →
      ∀ (orc : Profile n k → Oracle), IsDemandOracleFamily owner C v orc →
      ∃ estar : Fin n, IsTopItem v estar ∧
      ∃ xsel : Split k → ℕ → Profile n k → Finset (Fin n) → ℝ,
        IsM1Sel8 owner C v (B : ℝ) estar xsel ∧
      ∃ pay : Profile n k → Finset (Fin n) → Fin k → ℝ,
        (LotteryMech.mk (m1Prob owner v (B : ℝ) estar xsel) pay).IsBFInExpectation owner C (B : ℝ) ∧
        (∀ c, InClass C c →
          optAlg owner v (B : ℝ) c ≤ Cst * (1 + Real.log (zeta owner)) *
            (LotteryMech.mk (m1Prob owner v (B : ℝ) estar xsel) pay).expValue v c) ∧
        ∀ c, InClass C c → ∀ σ : ℕ, IsRatInstance σ v c →
          RealizesLottery P (orc c) (mechInput owner σ B)
            (p.eval (instSize σ (mechInput owner σ B)))
            (LotteryMech.mk (m1Prob owner v (B : ℝ) estar xsel) pay) c) ∧
    (∀ γ : ℚ, 2 < γ → ∃ Cst : ℝ, 0 < Cst ∧ ∃ P : Program, ∃ p : Polynomial ℕ,
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k)
      (C : Fin k → Set (CostFn n)), IsCostClass owner C → (∀ i, ∀ ci ∈ C i, IsSuperadditive ci) →
      ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v →
      ∀ (B : ℚ), 0 < B → NoOverbidding owner C (B : ℝ) →
      ∀ (orc : Profile n k → Oracle), IsCDemandOracleFamily owner C v orc →
      ∃ estar : Fin n, IsTopItem v estar ∧
      ∃ knap : Split k → Profile n k → ℝ, IsKnapApprox owner C v (B : ℝ) (γ : ℝ) knap ∧
      ∃ sel : Split k → ℕ → Profile n k → Finset (Fin n),
        IsM2Sel8 owner C v (B : ℝ) estar knap sel ∧
      ∃ pay : Split k × Fin (m2Levels owner (γ : ℝ) + 1) × Bool → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (m2Prob owner (γ : ℝ)) (m2Alloc owner v (γ : ℝ) estar knap sel)
            pay).IsUniversallyBF owner C (B : ℝ) ∧
        (∀ c, InClass C c →
          optAlg owner v (B : ℝ) c ≤ Cst * (1 + Real.log (zeta owner)) *
            (FinMixMech.ofRules (m2Prob owner (γ : ℝ)) (m2Alloc owner v (γ : ℝ) estar knap sel)
              pay).expValue v c) ∧
        ∀ c, InClass C c → ∀ σ : ℕ, IsRatInstance σ v c →
          RealizesMix P (orc c) (mechInput owner σ B) (p.eval (instSize σ (mechInput owner σ B)))
            (FinMixMech.ofRules (m2Prob owner (γ : ℝ)) (m2Alloc owner v (γ : ℝ) estar knap sel)
              pay) c)) := by
  intro h
  obtain ⟨_, _, _, _, run⟩ := h.2.2.1
  let owner : Fin 0 → Fin 1 := Fin.elim0
  let C : Fin 1 → Set (CostFn 0) := fun _ => {fun _ => 0}
  let v : Finset (Fin 0) → ℝ := fun _ => 0
  have hC : IsCostClass owner C := by
    intro i f hf
    obtain rfl : f = (fun _ => 0) := hf
    exact ⟨fun _ => rfl, rfl, fun _ _ _ => le_rfl⟩
  have hv : IsValuation v := ⟨rfl, fun _ => le_rfl⟩
  have hx : CompDesignBFM.IsXOS v := by
    refine ⟨{fun _ => 0}, fun S => ⟨⟨fun _ => 0, by simp, by simp [v]⟩, ?_⟩⟩
    rintro _ ⟨f, hf, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_singleton] at hf
    simp [hf, v]
  let orc : Profile 0 1 → Oracle := fun _ qs =>
    if qs.head? = some 0 ∨ qs.head? = some 3 then [] else [0]
  have ho : IsCDemandOracleFamily owner C v orc := by
    refine ⟨⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩, ?_⟩
    intro c hc _
    have hc0 (i : Fin 1) : c i = (fun _ => 0) := hc i
    have hz (S : Finset (Fin 0)) : totalCost owner c S = 0 := by
      simp [totalCost, hc0]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro κ A _
      exact ⟨∅, by simp [orc, encSet], Finset.empty_subset _, by simp [hz, v]⟩
    · intro S
      exact ⟨0, by simp [orc], by simp [v]⟩
    · intro i S
      exact ⟨0, by simp [orc], by simp [hc0]⟩
    · rintro κ V A _ ⟨T, _, ht⟩
      exact ⟨∅, by simp [orc, encSet], Finset.empty_subset _, ht, by simp [hz, v]⟩
  have hn : NoOverbidding owner C (1 : ℚ) := fun _ _ _ e => Fin.elim0 e
  have hd : IsDemandOracleFamily owner C v orc := ⟨ho.1, fun c hc hr => (ho.2 c hc hr).1⟩
  obtain ⟨e, _⟩ := run (by decide : 0 < 1) owner C hC v hv hx 1 one_pos hn orc hd
  exact Fin.elim0 e
