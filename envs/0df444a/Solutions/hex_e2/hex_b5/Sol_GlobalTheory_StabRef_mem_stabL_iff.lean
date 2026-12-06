-- Prove2me | solution 1 for GlobalTheory.StabRef.mem_stabL_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:26:17.778648+00:00
-- url     : https://prove2.me/submissions/aa02e460-bf87-4a8b-b1d9-999677a6df6a

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_5e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FreeN
import Definitions.hex_ca.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemStabLIff
import Theorems.hex_e8.hex_11.Thm_GlobalTheory_StabRef_coord_int
import Theorems.hex_20.hex_08.Thm_GlobalTheory_StabRef_coord_of_entB
import Theorems.hex_db.hex_46.Thm_GlobalTheory_StabRef_entB_eq
import Theorems.hex_f9.hex_30.Thm_GlobalTheory_StabRef_map_mem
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
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.StabRef
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
theorem solution : ∀ {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ), (q : E) ≠ 0 →
    ∀ (κ n c : ℕ), κ ≤ n → ∀ (γ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)),
    γ ∈ stabL E (n + c) (LocE.lamY P q n c fun i => i + 1) ↔
      (∀ p p', p < n + c → p' < n + c →
        IntAt P (LocE.entB q κ c n c n (fun i => i + 1) (fun i => i + 1) γ.toLinearMap p p')) ∧
      (∀ p p', p < n + c → p' < n + c →
        IntAt P (LocE.entB q κ c n c n (fun i => i + 1) (fun i => i + 1) (γ⁻¹ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)).toLinearMap p p')) := by
  intro E _ _ P q hq0 κ n c hk γ
  constructor
  · intro hγ
    have hγi : γ⁻¹ ∈ stabL E (n + c) (LocE.lamY P q n c fun i => i + 1) := Subgroup.inv_mem _ hγ
    refine ⟨fun p p' hp hp' => ?_, fun p p' hp hp' => ?_⟩
    · rw [entB_eq hk hp hp']
      exact coord_int hq0 hγ _ _
    · rw [entB_eq hk hp hp']
      exact coord_int hq0 hγi _ _
  · rintro ⟨h1, h2⟩
    intro x
    constructor
    · intro hx
      have e : (γ⁻¹ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)) (γ x) = x := LinearEquiv.symm_apply_apply γ x
      rw [← e]
      exact map_mem hq0 _ (coord_of_entB hk _ h2) hx
    · intro hx
      exact map_mem hq0 γ (coord_of_entB hk γ h1) hx
