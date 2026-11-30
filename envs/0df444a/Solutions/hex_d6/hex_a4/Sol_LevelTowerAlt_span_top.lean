-- Prove2me | solution 1 for LevelTowerAlt.span_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:20:59.942581+00:00
-- url     : https://prove2.me/submissions/1779c80b-0a05-4394-8296-f9351653a12b

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Theorems.hex_3c.hex_dd.Thm_LevelTowerAlt_basis_indep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  (R : RiemLat E g Λ)
namespace LevelTowerAlt
theorem _root_.solution : Submodule.span ℝ (Set.range R.P) = ⊤ := by
  haveI := R.free
  haveI := R.fin
  let e := Module.Free.chooseBasis ℤ Λ
  have hli := basis_indep R e
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ) = Module.finrank ℝ (Fin g → ℂ) := by
    rw [← Module.finrank_eq_card_basis e, R.rank, Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex, mul_comm]
  have htop := hli.span_eq_top_of_card_eq_finrank' hcard
  rw [eq_top_iff, ← htop]
  exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨e i, rfl⟩)
end LevelTowerAlt
