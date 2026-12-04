-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TypeLev.Cmp.prod_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:27:51.675583+00:00
-- url     : https://prove2.me/submissions/0a09a559-0a70-4e56-9eb4-995dfc3ab0e0

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Definitions.hex_90.hex_de.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitStab
import Definitions.hex_43.hex_8d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitIntLoc
import Definitions.hex_4b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSOfResSEqZero
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPtOfOfDecoRaw
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_fc.hex_9e.Thm_PI_KoszulExact_uniq
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeLev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable [StarRing E] {hc : CMData F E} [NeZero n] {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
omit [StarRing E] [NeZero n]
namespace GlobalTheory.Mem.Col2.TypeLev
namespace Cmp
theorem _root_.solution {σ : E →ₐ[F] E} {gp : Fin 2 → ℕ} {G : GLoc F E σ gp} (C : Cmp G SG) (f : SG → ℂ) :
    ∏ w, f w = ∏ j : Fin 2, ∏ᶠ (v : HeightOneSpectrum (𝓞 F)) (h : (gp j : 𝓞 F) ∈ v.asIdeal), f (C.W j v h) := by
  classical
  choose jj hj using C.all
  rw [← Finset.prod_fiberwise Finset.univ jj f]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [finprod_eq_prod_of_mulSupport_subset (s := (Finset.univ.filter fun w => jj w = j).image fun w : SG => underPl F w.1),
    Finset.prod_image]
  · refine Finset.prod_congr rfl fun w hw => ?_
    obtain rfl : jj w = j := (Finset.mem_filter.1 hw).2
    rw [finprod_eq_dif, dif_pos (hj w), ← C.uniq _ _ _ w rfl]
  · intro w _ w' _ e
    exact (C.uniq _ _ (hj w') w e).trans (C.uniq _ _ (hj w') w' rfl).symm
  · intro v hv
    have h : (gp j : 𝓞 F) ∈ v.asIdeal := by
      by_contra h
      apply hv
      show (∏ᶠ (h : (gp j : 𝓞 F) ∈ v.asIdeal), f (C.W j v h)) = 1
      rw [finprod_eq_dif, dif_neg h]
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨C.W j v h, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, C.ov j v h⟩)
    exact C.one _ _ v (by have := hj (C.W j v h); rwa [C.ov] at this) h
end Cmp
end GlobalTheory.Mem.Col2.TypeLev
