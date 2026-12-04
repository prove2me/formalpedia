-- Prove2me | solution 1 for GlobalTheory.ProjHol.exists_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:09:14.460968+00:00
-- url     : https://prove2.me/submissions/717d7ea9-9c52-4dd2-bcfd-5fc68f5e59f3

import Mathlib
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_a7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsStandardSmoothOfRelativeDimensionAwayJacobian
import Definitions.hex_34.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitTorusToAbelianVarietyConst
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_7f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RingKrullDimLeOfQuasiFinite
import Definitions.hex_b8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationRingStalk
import Theorems.hex_28.hex_d5.Thm_GlobalTheory_ProjHol_valuationRing_stalk
import Theorems.hex_27.hex_fd.Thm_GlobalTheory_TorusConst_exists_extension
import Theorems.hex_5c.hex_f3.Thm_GlobalTheory_TorusConst_valuationRing_stalk
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.WeierstrassCurve (scheme toSpec chartZ)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ProjHol
namespace GlobalTheory.ProjHol
theorem _root_.solution {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] {N : ℕ}
    (v : Fin (N + 1) → W.toAffine.CoordinateRing) (k : Fin (N + 1)) (hk : v k ≠ 0) :
    ∃ ψ : scheme W ⟶ PSpace K N, ψ ≫ PSpace.str K N = toSpec W ∧
      ∀ (e : W.toAffine.CoordinateRing →+* K), e (v k) ≠ 0 → ∀ hv,
        spMap e ≫ chartZ W ≫ ψ = GlobalTheory.ProjSpace.pt (e.comp (algebraMap K _)) (e ∘ v) hv := by
  let A := W.toAffine.CoordinateRing
  let B := Localization.Away (v k)
  have hu : IsUnit (algebraMap A B (v k)) := IsLocalization.Away.algebraMap_isUnit (v k)
  have hv : Ideal.span (Set.range (algebraMap A B ∘ v)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨k, rfl⟩) hu
  have h1 : IsOpenImmersion (spMap (algebraMap A B)) := IsOpenImmersion.of_isLocalization (v k)
  have : IsDomain B := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hk)
  have := isProper_str K N
  have : (PSpace K N).IsSeparated := ⟨by
    rw [← Limits.terminal.comp_from (PSpace.str K N)]
    infer_instance⟩
  obtain ⟨ψ, h₁, h₂⟩ := GlobalTheory.TorusConst.exists_extension (valuationRing_stalk (toSpec W))
    (spMap (algebraMap A B) ≫ chartZ W) (toSpec W) (PSpace.str K N)
    (GlobalTheory.ProjSpace.pt ((algebraMap A B).comp (algebraMap K A)) _ hv) (by
      rw [GlobalTheory.ProjSpace.pt_str, Category.assoc, GlobalTheory.WeierstrassCurve.chartZ_toSpec, ← Spec.map_comp]
      rfl)
  refine ⟨ψ, h₂, fun e he hv' => ?_⟩
  let e' : B →+* K := IsLocalization.Away.lift (v k) (IsUnit.mk0 _ he)
  have h3 : e'.comp (algebraMap A B) = e := IsLocalization.Away.lift_comp _ _
  have h4 : spMap e = spMap e' ≫ spMap (algebraMap A B) := by
    rw [← Spec.map_comp, ← h3]
    rfl
  rw [h4, Category.assoc, ← Category.assoc (spMap (algebraMap A B)), h₁, GlobalTheory.ProjSpace.spMap_pt]
  congr 1
  · rw [← RingHom.comp_assoc, h3]
  · exact funext fun j => RingHom.congr_fun h3 (v j)
end GlobalTheory.ProjHol
