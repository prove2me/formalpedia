-- Prove2me | solution 1 for GlobalTheory.DefClassFin.finite_doubleCoset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:30:56.698654+00:00
-- url     : https://prove2.me/submissions/e77fe45d-e083-4649-87e2-4d03b73c7215

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_30.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieMultLabelRank
import Definitions.hex_1d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryCentralizerOfCommutePadicPointsSpliStatement
import Definitions.hex_74.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionModuleStructure
import Definitions.hex_16.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TC
import Definitions.hex_eb.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BorelFiniteClassNumberCentraliserTorusStatement
import Definitions.hex_39.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialZeroLocusCoordinatesStatement
import Definitions.hex_c5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ClassNumberFiniteHolds
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleCosetDefiniteHermitianFormLevel
import Theorems.hex_de.hex_7c.Thm_GlobalTheory_DefClassFin_ccf_holds
import Theorems.hex_1c.hex_8f.Thm_GlobalTheory_DefClassFin_finite_of_cover
import Theorems.hex_84.hex_2f.Thm_GlobalTheory_DefClassFin_cover_of_relIndex
import Theorems.hex_35.hex_f0.Thm_GlobalTheory_DefClassFin_cover_KHT
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_ba.hex_e7.Thm_Formalism_L2_Col_KernelArgumentHypothesisScalar_prod
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_ac.hex_82.Thm_GlobalTheory_TwFin_prod
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.TorCls
open scoped TensorProduct Classical
open scoped Pointwise
open GlobalTheory GlobalTheory.DefClassFin
namespace GlobalTheory.DefClassFin
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p), G.a = 1 → ∀ (L : G.Level)
    (K' : Subgroup (Gr G 1)), Subgroup.Commensurable K' (KHT p G.m G.n 1 G.Fw) → ∀ B : GlobalTheory.LKDef.DForm G,
    Finite (DoubleCoset.Quotient (B.emb.range : Set (G.GAf × Gr G 1))
      ((L.K.toSubgroup.prod K' : Subgroup (G.GAf × Gr G 1)) : Set (G.GAf × Gr G 1))) := by
  intro p _ G _ L K' hK B
  obtain ⟨S, hS, hcov⟩ := cover_KHT ccf_holds G L B
  obtain ⟨S', hS', hcov'⟩ := cover_of_relIndex B.emb.range L.K.toSubgroup _ K' hK.1 S hS hcov
  exact finite_of_cover _ _ S' hS' hcov'
end GlobalTheory.DefClassFin
