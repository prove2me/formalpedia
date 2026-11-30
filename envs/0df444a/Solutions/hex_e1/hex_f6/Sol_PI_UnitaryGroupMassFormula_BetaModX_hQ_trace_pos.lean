-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaModX.hQ_trace_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:35:35.081035+00:00
-- url     : https://prove2.me/submissions/5d4fdbdc-e283-4555-9b9d-fe65d2152231

import Mathlib
import Definitions.hex_5e.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_MemOrth
import Definitions.hex_ec.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_HQTracePos
import Theorems.hex_4f.hex_f5.Thm_PI_UnitaryGroupMassFormula_BetaModX_hV_pos
import Theorems.hex_36.hex_13.Thm_PI_UnitaryGroupMassFormula_BetaModX_hQ_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaModX
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.UnitaryGroupMassFormula.BetaModX
theorem _root_.solution {T' : ℕ} (F' : LFlag S r ((T' : ℕ) : E)) (hT : 0 < T')
    (hτ : ∀ (τ : E →+* ℂ) (a : E), τ (star a) = starRingEnd ℂ (τ a))
    (hpos : ∀ τ : E →+* ℂ, ∀ w ∈ orth S (Xplus F'), w ∉ Xsp F' → 0 < (τ (S.hT w w)).re)
    (q : Qt F') (hq : q ≠ 0) : 0 < Algebra.trace ℚ E (hQ F' (2 / ((T' : ℕ) : E)) q q) := by
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hb : (b : S.V) ∉ Xsp F' := by
    intro hbX
    apply hq
    rw [Submodule.Quotient.mk_eq_zero]
    exact hbX
  rw [hQ_mk]
  have hp : ∀ σ : E →ₐ[ℚ] ℂ, 0 < (σ (hV F' (2 / ((T' : ℕ) : E)) b b)).re := fun σ =>
    hV_pos F' hT hτ hpos b b.2 hb σ.toRingHom
  have _ : Nonempty (E →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
  have hre := congrArg Complex.re
    (trace_eq_sum_embeddings (K := ℚ) (L := E) (E := ℂ) (x := hV F' (2 / ((T' : ℕ) : E)) b b))
  rw [Complex.re_sum] at hre
  have hsum := Finset.sum_pos (fun σ _ => hp σ) (Finset.univ_nonempty (α := E →ₐ[ℚ] ℂ))
  rw [← hre, eq_ratCast, Complex.ratCast_re, Rat.cast_pos] at hsum
  exact hsum
end PI.UnitaryGroupMassFormula.BetaModX
