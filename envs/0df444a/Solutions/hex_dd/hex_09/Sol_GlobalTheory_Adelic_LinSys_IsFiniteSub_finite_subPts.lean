-- Prove2me | solution 1 for GlobalTheory.Adelic.LinSys.IsFiniteSub.finite_subPts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:10:57.079245+00:00
-- url     : https://prove2.me/submissions/b26648f8-f4a7-4fd4-99d7-0b35bf91e674

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_42.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqSecHomSecToPow
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_36.hex_e0.Thm_GlobalTheory_Points_ext_of_valR
import Theorems.hex_2a.hex_96.Thm_GlobalTheory_Twist_SecModule_of_injective
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open GlobalTheory GlobalTheory.Adelic
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.Points GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal)
open GlobalTheory.Adelic.LinSys
variable {k : Type} [Field k] (S : LinSys k)
namespace GlobalTheory.Adelic.LinSys
namespace IsFiniteSub
theorem _root_.solution {S : LinSys k} {I : S.Y.IdealSheafData} (h : S.IsFiniteSub I) (Ω : Type) [Field Ω]
    [Algebra k Ω] : (S.subPts I Ω).Finite := by
  have : IsFinite (I.subschemeι ≫ S.str) := h
  have : IsAffine I.subscheme := isAffine_of_isAffineHom (I.subschemeι ≫ S.str)
  letI := algebraΓOfHom (I.subschemeι ≫ S.str)
  have : Module.Finite k Γ(I.subscheme, ⊤) :=
    (I.subschemeι ≫ S.str).finite_appTop.comp (RingHom.Finite.of_surjective _
      (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.surjective)
  let Z := PtsOver (I.subschemeι ≫ S.str) (spMap (algebraMap k Ω))
  let e : Z → (Γ(I.subscheme, ⊤) →ₐ[k] Ω) := fun z =>
    { (valMap z.1 ⊤ (le_preimage_top _)).hom with
      commutes' := fun a => by
        have h₁ := valR_comp z.1 (I.subschemeι ≫ S.str) ⊤ ((Scheme.ΓSpecIso (.of k)).inv.hom a)
        rw [z.2, valR_specMap (CommRingCat.ofHom (algebraMap k Ω)) a] at h₁
        exact (valR_eq z.1 ⊤ (le_preimage_top _) _).symm.trans h₁.symm }
  have : Finite Z := Finite.of_injective e fun z z' hz => Subtype.ext
    (ext_of_valR (isAffineOpen_top _) (le_preimage_top _) (le_preimage_top _) fun f =>
      (valR_eq _ _ _ f).trans ((congrArg (fun q : _ →ₐ[k] Ω => q f) hz).trans (valR_eq _ _ _ f).symm))
  refine (Set.finite_range (PtsOver.map I.subschemeι rfl _ : Z → S.Pt Ω)).subset ?_
  rintro x ⟨z, hz⟩
  exact ⟨⟨z, by rw [← Category.assoc, hz, x.2]⟩, Subtype.ext hz⟩
end IsFiniteSub
end GlobalTheory.Adelic.LinSys
