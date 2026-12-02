-- Prove2me | solution 1 for UnitaryProducts.contDiffAt_evol_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:23:54.639488+00:00
-- url     : https://prove2.me/submissions/1d46c00e-ae56-461b-9c17-96a889ba93eb

module
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open scoped Real
open NormedSpace Complex Set MeasureTheory UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (X₀ : 𝕄) {n : WithTop ℕ∞} :
    ContDiffAt ℂ n (fun X : 𝕄 ↦ evol X 1) X₀ := by
  have hanal : AnalyticAt ℂ (NormedSpace.exp : 𝕄 → 𝕄) ((-I) • X₀) :=
    NormedSpace.exp_analytic (𝕂 := ℂ) _
  have hlin : ContDiffAt ℂ n (fun X : 𝕄 ↦ (-I : ℂ) • X) X₀ :=
    (contDiff_id.const_smul _).contDiffAt
  have heq : (fun X : 𝕄 ↦ evol X 1) = (NormedSpace.exp : 𝕄 → 𝕄) ∘ fun X : 𝕄 ↦ (-I : ℂ) • X := by
    funext X; simp [evol]
  rw [heq]
  exact hanal.contDiffAt.comp X₀ hlin
end UnitaryProducts
