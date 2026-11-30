-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_realises_tpow_e70b12063344
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:46:45.260419+00:00
-- url     : https://prove2.me/submissions/5f9c6a0b-e314-4b46-95cb-1384236ecc09

import Mathlib
import Definitions.hex_3b.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherTail
import Definitions.hex_49.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastFurther
import Definitions.hex_72.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisExtra
import Definitions.hex_b8.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestTer
import Definitions.hex_f7.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OfPowRealises

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (hT : TensorRealises.Statement) (hB : BaseRealises.Statement)
    {F : Type} [Field F] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {Ω : Type} [Field Ω] [Algebra F Ω] {y : (Σ k, ι k) → Ω} {k₀ : K} {N : ℕ} {e : ι k₀ ≃ Fin (N + 1)}
    (hmod : IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase F y k₀) {β : K → ℤ}
    {Q : Kleiman.LineBundle F (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm)} (hQ : BundleRealises y k₀ Q β) :
    ∀ p : ℕ, BundleRealises y k₀ (Q.tpow p) (p • β)
  | 0 => by
    have h0 := hB F K ι Ω y k₀ N e _ rfl hmod 0
    rw [zero_smul] at h0
    rw [zero_smul]
    exact h0
  | p + 1 => by
    have h := hT F K ι Ω y k₀ N e hmod (Q.tpow p) Q (p • β) β (solution hT hB hmod hQ p) hQ
    rw [succ_nsmul]
    exact h
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
