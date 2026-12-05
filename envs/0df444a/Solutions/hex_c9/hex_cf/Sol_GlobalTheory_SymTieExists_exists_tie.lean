-- Prove2me | solution 1 for GlobalTheory.SymTieExists.exists_tie
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:56:54.497273+00:00
-- url     : https://prove2.me/submissions/e595411f-fbbd-4e56-bc2b-66205fa859cd

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_17.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsSymmetricPositionLevel
import Definitions.hex_8e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAddChar
import Theorems.hex_51.hex_0a.Thm_GlobalTheory_SymLevelExists_exists_isSymLevel
import Theorems.hex_a1.hex_9c.Thm_GlobalTheory_SymTieExists_exists_addChar
import Theorems.hex_78.hex_96.Thm_GlobalTheory_SymTieExists_exists_residue
import Theorems.hex_b9.hex_86.Thm_GlobalTheory_SymTieExists_exists_tame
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
open GlobalTheory GlobalTheory.SymTieExists
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
theorem solution : ∀ (E K k : Type) [Field E] [NumberField E] [StarRing E] [Field K] [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (ι : E →+* k) (ϖ : kˣ)
    (σ₀ : K →+* ℂ) (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (ρ κ : ℕ),
    IsCompl P q ι ϖ → GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsUnif ϖ → ψ₀ ≠ 1 → ∃ S : SymData k (2 * ρ) κ, Comparison₂ P q ι σ₀ ψ₀ χ S := by
  intro E K k _ _ _ _ _ _ _ _ P q ι ϖ σ₀ ψ₀ χ ρ κ hc hϖ hψ₀
  obtain ⟨r, hr, h0, hred⟩ := exists_residue P ι hc.int hc.dense
  haveI : Finite (𝓞 E ⧸ P.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ P.ne_bot
  let α : AddChar (𝓞 E ⧸ P.asIdeal) Circle := AddChar.circleEquivComplex.symm (σ₀.toMonoidHom.compAddChar ψ₀)
  have hαv : ∀ t, (α t : ℂ) = σ₀ (ψ₀ t) := fun t =>
    DFunLike.congr_fun (AddChar.circleEquivComplex.apply_symm_apply (σ₀.toMonoidHom.compAddChar ψ₀)) t
  have hα : α ≠ 1 := by
    intro h
    refine hψ₀ (AddChar.ext _ _ fun t => σ₀.injective ?_)
    rw [← hαv, h]
    simp
  obtain ⟨ψ, hψ, hψv⟩ := exists_addChar ϖ hϖ r hr (fun x => (h0 x).2) α hα
  choose μ hμ hμv using fun i =>
    exists_tame r (fun x => (h0 x).2) ((Units.map σ₀.toMonoidHom).comp (χ (i - 1)))
  obtain ⟨L, hL⟩ := GlobalTheory.SymLevelExists.exists_isSymLevel k ψ hψ ϖ hϖ ρ κ (2 * ρ + 1)
  refine ⟨SymData.mk ψ ϖ ρ L μ hμ hψ hϖ rfl hL, hc, fun a ha => ?_, fun i a u ha hu e => ?_⟩
  · have h := hψv ⟨ι a, (hc.int a).2 ha⟩
    rw [hred] at h
    change (ψ (ι (a / (q : E))) : ℂ) = _
    rw [map_div₀, ← hc.unif, ← hαv, ← h]
  · let x : 𝒪[k] := ⟨ι a, (hc.int a).2 ha⟩
    have hx : IsUnit x := by
      by_contra h
      have h1 := (h0 x).2 (Valuation.Integer.not_isUnit_iff_valuation_lt_one.1 h)
      rw [hred] at h1
      haveI := P.isPrime
      exact hu.ne_zero h1
    have e1 : Units.map (𝒪[k]).subtype.toMonoidHom hx.unit = u := Units.ext e.symm
    have e2 : Units.map r.toMonoidHom hx.unit = hu.unit := Units.ext (hred a _)
    change (μ (i + 1) u : ℂ) = _
    rw [← e1, hμv, e2, LocE.unitV, dif_pos hu]
    rfl
