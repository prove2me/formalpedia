-- Prove2me | solution 1 for GlobalTheory.SgInfDD.DD_stable_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:47:48.806145+00:00
-- url     : https://prove2.me/submissions/793b32e5-6c4f-44a7-ba1d-88251e9dbf48

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_ca.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsDenseInvariant
import Theorems.hex_96.hex_bb.Thm_GlobalTheory_SgInfDD_smooth_dsig
import Theorems.hex_2d.hex_fd.Thm_GlobalTheory_SgInfDD_lie_conj
import Theorems.hex_01.hex_ac.Thm_GlobalTheory_SgInfDD_dsig_conj
import Theorems.hex_97.hex_c0.Thm_GlobalTheory_SgInfDD_DD_stable
import Theorems.hex_ff.hex_35.Thm_GlobalTheory_SgInfDD_DD_dense
import Theorems.hex_cd.hex_cf.Thm_GlobalTheory_SgInfDD_DD_le_Vinf
import Theorems.hex_5b.hex_ca.Thm_GlobalTheory_SgInfDD_Vinf_smooth
import Theorems.hex_be.hex_50.Thm_GlobalTheory_SgInfDD_Vinf_stable
import Theorems.hex_1a.hex_76.Thm_GlobalTheory_SgInfDD_Vinf_dsig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SgInfDD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mat k r → (H →L[ℂ] H)}
namespace GlobalTheory.SgInfDD
theorem _root_.solution : ∀ (k r : ℕ) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Mat k r → (H →L[ℂ] H)) (w : H), IsURepOn (GG k r) σ →
    (∀ g ∈ GG k r, ∀ v ∈ DD σ w, σ g v ∈ DD σ w) ∧
    (IsIrredOn (GG k r) σ → w ≠ 0 → Dense (DD σ w : Set H)) ∧ DD σ w ≤ Vinf σ w ∧
    (∀ v, IsSmoothVec σ v → (∀ g ∈ GG k r, IsSmoothVec σ (σ g v)) ∧
      ∀ Y, InLieHpk k r Y → IsSmoothVec σ (dsig σ Y v) ∧
        ∀ g ∈ GG k r, InLieHpk k r (g * Y * g⁻¹) ∧ σ g (dsig σ Y v) = dsig σ (g * Y * g⁻¹) (σ g v)) ∧
    (IsSmoothVec σ w → (∀ v ∈ Vinf σ w, IsSmoothVec σ v) ∧ (∀ g ∈ GG k r, ∀ v ∈ Vinf σ w, σ g v ∈ Vinf σ w) ∧
      ∀ Y, InLieHpk k r Y → ∀ v ∈ Vinf σ w, dsig σ Y v ∈ Vinf σ w) := by
  intro k r H _ _ _ σ w hσ
  refine ⟨fun g hg v hv => DD_stable hσ w hg hv, fun hirr hw => DD_dense hσ hirr hw, DD_le_Vinf w,
    fun v hv => ⟨fun g hg => Formalism.MainNotions.LowestKTypeMultiplicity.smooth_orbit hσ hv hg, fun Y hY =>
      ⟨smooth_dsig hσ hv hY, fun g hg => ⟨lie_conj hg hY, dsig_conj hσ hv hY hg⟩⟩⟩,
    fun hw => ⟨Vinf_smooth hσ hw, fun g hg v hv => Vinf_stable hσ hw hg hv, fun Y hY => Vinf_dsig hσ hw hY⟩⟩
end GlobalTheory.SgInfDD
