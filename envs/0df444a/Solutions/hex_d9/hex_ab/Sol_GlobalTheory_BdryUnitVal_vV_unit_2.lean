-- Prove2me | solution 2 for GlobalTheory.BdryUnitVal.vV_unit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:07:47.181486+00:00
-- url     : https://prove2.me/submissions/b0fa46a7-28d9-4b41-8799-8bc64aa9e162

import Mathlib
import Definitions.hex_34.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadsZero
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_70.hex_de.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsHorizontalGeneratorOfCharts_f0ad16e2bc421ec8
import Definitions.hex_25.hex_47.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactification_bcf75bfa1b1cbe2d
import Definitions.hex_1a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FlatSectionAndDegree
import Definitions.hex_17.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeterminantSectionRule
import Definitions.hex_d4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryExtensionIndependentOfModel
import Definitions.hex_ec.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieEigenBasisOfIntegralFramedPointStatement
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_97.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsExtraTer
import Definitions.hex_87.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RuleSectionNowhereVanishingReal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4a.hex_b8.Thm_GlobalTheory_Reg_ChartInt_vV_unit
import Theorems.hex_fd.hex_c4.Thm_GlobalTheory_Reg_Transfer_vV_unit
import Theorems.hex_a1.hex_a3.Thm_GlobalTheory_Reg_TrivBound_vV_unit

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
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.BdryUnit
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.BdryUnitVal
theorem solution (T : CDVR) (u : T.V) (hu : IsUnit u) : vV T.V (algebraMap T.V T.Fr u) = 0 := by
  unfold vV valV
  have h1 : (IsDiscreteValuationRing.maximalIdeal T.V).valuation T.Fr (algebraMap T.V T.Fr u) = 1 := by
    rw [HeightOneSpectrum.valuation_eq_one_iff_notMem]
    intro h
    exact (IsLocalRing.mem_maximalIdeal _).1 (by simpa [IsDiscreteValuationRing.maximalIdeal] using h) hu
  rw [h1]; simp
