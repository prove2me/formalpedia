-- Prove2me | solution 1 for GlobalTheory.IoEx.exists_isIo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:14:59.191326+00:00
-- url     : https://prove2.me/submissions/3a4b25b5-fe73-4717-94a3-3d56cab01c15

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesAndDerivUniqueOfCoefficients
import Definitions.hex_93.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralBasisOfIntegralAlgebraicElements
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnitStatement
import Definitions.hex_55.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveExpansionQuotientLevelOneStatement
import Definitions.hex_24.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTranslationInvariantSubfieldIffExponentsStatement
import Definitions.hex_3d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLocalValueOfQuotientAddOfCommonDenominator
import Theorems.hex_67.hex_57.Thm_GlobalTheory_IoEx_val_one
import Theorems.hex_f2.hex_f1.Thm_GlobalTheory_IoEx_mem_RS
import Theorems.hex_83.hex_95.Thm_GlobalTheory_IoEx_coeff_one_mem
import Theorems.hex_8f.hex_73.Thm_GlobalTheory_IoEx_val_exists
import Theorems.hex_89.hex_f4.Thm_GlobalTheory_IoEx_isQ_uniq
import Theorems.hex_9a.hex_19.Thm_GlobalTheory_IoEx_isQ_mul
import Theorems.hex_72.hex_de.Thm_GlobalTheory_IoEx_isQ_add
import Theorems.hex_8c.hex_c3.Thm_GlobalTheory_IoEx_isQ_zero
import Theorems.hex_a3.hex_6a.Thm_GlobalTheory_IoEx_isQ_one
import Theorems.hex_6a.hex_e1.Thm_GlobalTheory_IoEx_isQ_exists
import Theorems.hex_a7.hex_7f.Thm_GlobalTheory_IoEx_isQ_gal
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.IoEx
namespace GlobalTheory.IoEx
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : GlobalTheory.KZ.Tower Ω ε), (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) →
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (A : ValuationSubring Ω), ((p : ℕ) : Ω) ∈ A.nonunits → ∀ (Ωl : Type) [Field Ωl] [Algebra (O0 p) Ωl], IsClo p Ωl → ∀ (T : GlobalTheory.K5.Tower p Ωl) (j : Ω →+* Ωl), IsCusp ε A T j → ∀ (n : ℕ) (ψ : O0 p →+* Ωl), IsReb T n ψ → ∃ io : KT X (p ^ n) →+* Ωl, IsIo X A T j n ψ io := by
  intro Ω _ _ _ ε X hX p _ _ A hpA Ωl _ _ hclo T j hcusp n ψ hreb
  have hint := hcusp.int
  have halg := hcusp.alg
  choose io hio using fun y : KT X (p ^ n) => isQ_exists hX hpA hclo hreb hint halg (y : X.K) y.2
  refine ⟨{ toFun := io
            map_one' := isQ_uniq hclo hreb hint halg (hio 1) isQ_one
            map_mul' := fun y1 y2 =>
              isQ_uniq hclo hreb hint halg (hio (y1 * y2)) (isQ_mul hclo hreb (hio y1) (hio y2))
            map_zero' := isQ_uniq hclo hreb hint halg (hio 0) isQ_zero
            map_add' := fun y1 y2 =>
              isQ_uniq hclo hreb hint halg (hio (y1 + y2)) (isQ_add hclo hreb hint halg (hio y1) (hio y2)) }, ?_, ?_⟩
  · intro y S hy
    obtain ⟨x, hx⟩ := val_exists (n := n) (ψ := ψ) hclo hint halg (S := S) (fun r => mem_RS.2 (hy r))
    have hQ : IsQ X A j n ψ (y : X.K) x :=
      ⟨y, 1, 1, S, x, 1, ⟨one_ne_zero, y.2, one_mem _, by simp,
        fun r => ⟨mem_RS.2 (hy r), by rw [map_one]; exact coeff_one_mem _ r⟩⟩, hx,
        by rw [map_one]; exact val_one, one_ne_zero, by simp⟩
    rw [← isQ_uniq hclo hreb hint halg (hio y) hQ] at hx
    exact hx
  · intro g s hq hgs y y' hy'
    have h1 := isQ_gal hclo hreb hint g s hq hgs (hio y)
    rw [← hy'] at h1
    exact isQ_uniq hclo hreb hint halg h1 (hio y')
end GlobalTheory.IoEx
