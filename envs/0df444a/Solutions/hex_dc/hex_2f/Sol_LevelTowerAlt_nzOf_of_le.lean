-- Prove2me | solution 1 for LevelTowerAlt.nzOf_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:10:25.589735+00:00
-- url     : https://prove2.me/submissions/ddafc061-8ced-42bc-908f-f5a8c2131e3f

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Definitions.hex_5c.hex_98.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteOfTorsion
import Theorems.hex_44.hex_24.Thm_LevelTowerAlt_relIndex_matrix
import Theorems.hex_61.hex_19.Thm_LevelTowerAlt_prod_normSq
import Theorems.hex_ca.hex_4b.Thm_LevelTowerAlt_gram_matrix
import Theorems.hex_db.hex_28.Thm_LevelTowerAlt_eigComp_eq
import Theorems.hex_55.hex_5e.Thm_LevelTowerAlt_proj_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate ComplexOrder
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  {Ψ : Type} [Fintype Ψ] (R : RiemLat E g Λ)
namespace LevelTowerAlt
theorem _root_.solution {σ : Ψ → (𝓞 E →+* ℂ)} (hσ : IsCMFam σ) {I : Submodule (𝓞 E) Λ} {r : ℕ} {v w : Fin r → Λ}
    (hv : IsNzFamily I r v) (hw : LinearIndependent (𝓞 E) w)
    (hle : ∀ b, w b ∈ Submodule.span (𝓞 E) (Set.range v)) : R.nzOf σ I w = R.nzOf σ I v := by
  classical
  obtain ⟨_, hvI, hvli, _⟩ := hv
  have hex : ∀ b, ∃ c : Fin r → 𝓞 E, ∑ a, c a • v a = w b := fun b =>
    (Submodule.mem_span_range_iff_exists_fun (𝓞 E)).1 (hle b)
  choose c hc using hex
  let A : Matrix (Fin r) (Fin r) (𝓞 E) := Matrix.of fun a b => c b a
  have hAw : ∀ b, w b = ∑ a, A a b • v a := fun b => (hc b).symm
  obtain ⟨hdet, hidx⟩ := relIndex_matrix hvli hw A hAw
  have hwv : Submodule.span (𝓞 E) (Set.range w) ≤ Submodule.span (𝓞 E) (Set.range v) :=
    Submodule.span_le.2 (by rintro _ ⟨b, rfl⟩; exact hle b)
  have hvle : Submodule.span (𝓞 E) (Set.range v) ≤ I :=
    Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact hvI a)
  have hmul := AddSubgroup.relIndex_mul_relIndex
    (Submodule.span (𝓞 E) (Set.range w)).toAddSubgroup (Submodule.span (𝓞 E) (Set.range v)).toAddSubgroup
    I.toAddSubgroup hwv hvle
  have hnum : ∀ τ, (R.gram fun b => eigComp R.B (σ τ) (R.P (w b))).det.re =
      Complex.normSq (σ τ A.det) * (R.gram fun a => eigComp R.B (σ τ) (R.P (v a))).det.re := by
    intro τ
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    apply gram_matrix
    intro b
    simp only [eigComp_eq, hAw b, map_sum, R.act, proj_act, Matrix.map_apply]
  have hN : ((Algebra.norm ℤ A.det).natAbs : ℝ) ≠ 0 := by
    exact_mod_cast Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hdet)
  unfold RiemLat.nzOf
  rw [Finset.prod_congr rfl (fun τ _ => hnum τ), Finset.prod_mul_distrib, prod_normSq hσ, ← hmul, hidx]
  push_cast
  rw [mul_div_mul_left _ _ hN]
end LevelTowerAlt
