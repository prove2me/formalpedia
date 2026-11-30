-- Prove2me | solution 1 for GlobalTheory.QCoh.spanStalks_of_forall_exists_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:34:33.708375+00:00
-- url     : https://prove2.me/submissions/7dba4264-ae08-416d-9c22-8fd6938a5047

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqMulSecOfEqZpowSec
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_d3.hex_86.Thm_GlobalTheory_QCoh_isLocalizedModule_germLinear
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self homOfLinear toMod)
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM germ_resM)
open GlobalTheory
open GlobalTheory.QCoh
variable {X : Scheme.{0}} {F G : X.Modules} {ι : Type}
namespace GlobalTheory.QCoh
theorem _root_.solution [F.IsQuasicoherent] (s : ι → Γ(F, ⊤))
    (h : ∀ x : X, ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧
      Submodule.span Γ(X, V) (Set.range fun i => resM F (le_top : V ≤ ⊤) (s i)) = ⊤) : SpanStalks s := by
  intro x
  obtain ⟨V, hV, hx, hs⟩ := h x
  obtain ⟨x, rfl⟩ : ∃ x' : V, x' = x := ⟨⟨x, hx⟩, rfl⟩
  have := hV.isLocalization_stalk x
  have := isLocalizedModule_germLinear F hV x
  refine top_le_iff.1 ((span_eq_top_of_isLocalizedModule (X.presheaf.stalk (x : X))
    (hV.primeIdealOf x).asIdeal.primeCompl (germLinear F x) (Submodule.span_univ)).ge.trans
      (Submodule.span_le.2 ?_))
  rintro _ ⟨t, -, rfl⟩
  exact germ_mem_span s x.2 (hs.ge trivial)
end GlobalTheory.QCoh
