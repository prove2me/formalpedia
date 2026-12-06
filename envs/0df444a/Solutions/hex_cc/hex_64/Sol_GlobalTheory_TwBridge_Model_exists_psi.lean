-- Prove2me | solution 1 for GlobalTheory.TwBridge.Model.exists_psi
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:41:34.680436+00:00
-- url     : https://prove2.me/submissions/c00e16a9-eb49-4d8c-850a-a8044a613b40

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_70.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RanksFourToFrame
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsGLExistsUnique
import Theorems.hex_4b.hex_e0.Thm_GlobalTheory_SymBridge_ComplRes_intAt_coe
import Theorems.hex_7e.hex_e0.Thm_GlobalTheory_SymBridge_ComplRes_q_ne_zero
import Theorems.hex_86.hex_5b.Thm_GlobalTheory_SymTieExists_circle_roots
import Theorems.hex_1b.hex_3e.Thm_GlobalTheory_SymTieExists_hom_extend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.TwBridge GlobalTheory.TwBridge.Model
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymBridge GlobalTheory.SymTieExists
variable {E K k : Type} [Field E] [NumberField E] [Field K]
  [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution (P : HeightOneSpectrum (𝓞 E)) (q D : ℕ) (ι : E →+* k) (ϖ : kˣ) (σ₀ : K →+* ℂ) (psi : E → K)
    (hc : IsCompl P q ι ϖ) (hϖ : GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsUnif ϖ) (hD : 1 ≤ D)
    (hadd : ∀ x y, IntAt P ((q : E) ^ D * x) → IntAt P ((q : E) ^ D * y) → psi (x + y) = psi x * psi y)
    (hint : ∀ x, IntAt P x → psi x = 1) (hne : psi ((q : E)⁻¹) ≠ 1) :
    ∃ ψ : AddChar k Circle, HasConductor ψ 1 ∧ ∀ a, IntAt P ((q : E) ^ D * a) → (ψ (ι a) : ℂ) = σ₀ (psi a) := by
  have hq := ComplRes.q_ne_zero hc
  let A : AddSubgroup E := (𝒪[k].toAddSubgroup.comap ι.toAddMonoidHom).comap (AddMonoidHom.mulLeft ((q : E) ^ D))
  have hA : ∀ a, a ∈ A ↔ IntAt P ((q : E) ^ D * a) := fun a => hc.int _
  have h0 : psi 0 = 1 := hint 0 ((hc.int 0).1 (by simp))
  have hpow : ∀ (n : ℕ) (a : A), psi (n • (a : E)) = psi a ^ n := by
    intro n a
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [succ_nsmul, hadd _ _ ((hA _).1 (A.nsmul_mem a.2 n)) ((hA _).1 a.2), ih, pow_succ]
  have hq' : q ^ D ≠ 0 := pow_ne_zero _ (by rintro rfl; simp at hq)
  have hnorm : ∀ a : A, ‖σ₀ (psi a)‖ = 1 := fun a => by
    have h1 : psi a ^ (q ^ D) = 1 := by
      rw [← hpow, hint]
      simpa [nsmul_eq_mul] using (hA _).1 a.2
    have h2 : ‖σ₀ (psi a)‖ ^ (q ^ D) = 1 := by rw [← norm_pow, ← map_pow, h1, map_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq').1 h2
  let f : A →+ Additive Circle :=
    { toFun := fun a => Additive.ofMul ⟨σ₀ (psi a), by simpa [Submonoid.unitSphere] using hnorm a⟩
      map_zero' := congrArg Additive.ofMul (Subtype.ext (by simp [h0]))
      map_add' := fun a b => congrArg Additive.ofMul (Subtype.ext (by
        change σ₀ (psi ((a : E) + b)) = σ₀ (psi a) * σ₀ (psi b)
        rw [hadd _ _ ((hA _).1 a.2) ((hA _).1 b.2), map_mul])) }
  have hf : ∀ a : A, ((Additive.toMul (f a) : Circle) : ℂ) = σ₀ (psi a) := fun _ => rfl
  let j : A →+ k ⧸ 𝒪[k].toAddSubgroup := (QuotientAddGroup.mk' _).comp (ι.toAddMonoidHom.comp A.subtype)
  have hker : j.ker ≤ f.ker := fun a ha => by
    have h1 : ι a ∈ 𝒪[k] := (QuotientAddGroup.eq_zero_iff _).1 ha
    refine congrArg Additive.ofMul (Subtype.ext ?_)
    change σ₀ (psi a) = 1
    rw [hint _ ((hc.int _).1 h1), map_one]
  obtain ⟨g, hg⟩ := hom_extend circle_roots (QuotientAddGroup.kerLift j) (QuotientAddGroup.kerLift_injective j)
    (QuotientAddGroup.lift _ f hker)
  let ψ : AddChar k Circle := AddChar.toAddMonoidHomEquiv.symm (g.comp (QuotientAddGroup.mk' _))
  have hv : ∀ a, IntAt P ((q : E) ^ D * a) → (ψ (ι a) : ℂ) = σ₀ (psi a) := fun a ha => by
    have := hg (QuotientAddGroup.mk ⟨a, (hA a).2 ha⟩)
    rw [QuotientAddGroup.kerLift_mk, QuotientAddGroup.lift_mk] at this
    rw [← hf ⟨a, (hA a).2 ha⟩, ← this]
    rfl
  refine ⟨ψ, fun x => ⟨fun h => ?_, fun h y hy => ?_⟩, hv⟩
  · by_contra hx
    rw [Units.val_one, map_one, not_le] at hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have hxi : valuation k x⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx
    have h2 := (hϖ _).1 hxi
    have h3 : valuation k (ϖ : k)⁻¹ ≤ valuation k x := by
      rw [map_inv₀] at h2 ⊢
      exact inv_le_of_inv_le₀ (by simp [zero_lt_iff, hx0]) h2
    have h4 := h _ h3
    have h5 : IntAt P ((q : E) ^ D * (q : E)⁻¹) := by
      obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
      rw [pow_succ, mul_inv_cancel_right₀ hq]
      have := ComplRes.intAt_coe (P := P) ((q : 𝓞 E) ^ d)
      simpa using this
    have h6 := hv _ h5
    rw [map_inv₀, ← hc.unif, h4] at h6
    exact hne (σ₀.injective (by rw [← h6]; simp))
  · have hy1 : y ∈ 𝒪[k] := (Valuation.mem_integer_iff _ _).2 (by simpa using hy.trans h)
    have : (QuotientAddGroup.mk' 𝒪[k].toAddSubgroup) y = 0 := (QuotientAddGroup.eq_zero_iff _).2 hy1
    change Additive.toMul (g ((QuotientAddGroup.mk' 𝒪[k].toAddSubgroup) y)) = 1
    rw [this, map_zero]
    rfl
