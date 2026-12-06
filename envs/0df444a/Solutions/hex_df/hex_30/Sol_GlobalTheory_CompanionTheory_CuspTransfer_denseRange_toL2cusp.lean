-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CuspTransfer.denseRange_toL2cusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:46:40.528486+00:00
-- url     : https://prove2.me/submissions/042604c3-b39e-4d28-ab37-e644da5c9832

import Mathlib
import Definitions.hex_f4.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousResQ
import Definitions.hex_12.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureNormOneProductStatement
import Definitions.hex_47.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainSplitCentreProductStatement
import Definitions.hex_78.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralSplitCentreInvariantStatement
import Definitions.hex_e8.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalRestrictMemCuspidalL2Statement
import Definitions.hex_13.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactSupportSplitCentreFactorStatement
import Definitions.hex_a3.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalL2NormOneIsometry
import Theorems.hex_ac.hex_a8.Thm_GlobalTheory_CompanionTheory_CuspTransfer_coe_toL2cusp
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_db.hex_0b.Thm_GlobalTheory_CuspRep_CuspidalL2GL_leftInv_of_mem_cuspCont
import Theorems.hex_d4.hex_94.Thm_GlobalTheory_CuspRep_CuspidalL2GL_memL2_of_ae_eq
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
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
open NumberField MeasureTheory Topology GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.CuspidalSpectrum
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspTransfer
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (μ : Measure (GA E a)) [μ.IsHaarMeasure] (ν : Measure (normOneGL E a)) [ν.IsHaarMeasure]
namespace GlobalTheory.CompanionTheory.CuspTransfer
theorem _root_.solution : DenseRange (toL2cusp μ) := by
  rw [DenseRange, Subtype.dense_iff]
  intro y hy
  refine closure_mono ?_ (show y ∈ closure (cuspContinuousL2 μ : Set (L2 (latticeGL E a) μ)) from hy)
  rintro F ⟨φ, hφ, e⟩
  have h2 := memL2_of_ae_eq (leftInv_of_mem_cuspCont hφ) e
  refine ⟨toL2cusp μ ⟨φ, hφ, h2⟩, ⟨_, rfl⟩, ?_⟩
  rw [coe_toL2cusp]
  exact l2DiscreteQuotient_ext_iff_lift_ae_eq.2 (h2.lift_toL2_ae_eq.trans e.symm)
end GlobalTheory.CompanionTheory.CuspTransfer
