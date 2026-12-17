-- Prove2me | Theorems.hex_20.hex_2f.Thm_GlobalTheory_HeckeUnif_eq_zero_of_real_smul_mem
-- name    : GlobalTheory.HeckeUnif.eq_zero_of_real_smul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:25:46.167146+00:00
-- url     : https://prove2.me/theorems/202fdbee-b1a4-5347-84e6-b514ab935d7d
-- title:
--   Hecke Unif: eq zero of real smul mem
-- statement:
--   The Hecke Unif construction uses the eq zero of real smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueLinearLiftOfHom.lean#L100-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueLinearLiftOfHom.lean#L100-L121

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeckeMap
import Definitions.hex_0c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationAtCorrespondOfCartesian
import Definitions.hex_ab.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexFibreExponentialKernelFullLatticeStatement
import Definitions.hex_b6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueLinearLiftOfHolomorphicAbelianVariet
import Definitions.hex_a5.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolPairA
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_3c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsIffOfIsGrpPullbackComm
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_0a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleDiagonalPullbackBaseChange
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_d7.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBimultiplicativeWeilPairingTorsionAxes
import Definitions.hex_69.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLinearLiftOfHom
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.HeckeUnif
open GlobalTheory.TangentOrigin

theorem GlobalTheory.HeckeUnif.eq_zero_of_real_smul_mem {g : ℕ} (A : AddSubgroup (Fin g → ℂ)) (hA : DiscreteTopology A) (z : Fin g → ℂ)
    (hz : ∀ r : ℝ, (r : ℂ) • z ∈ A) : z = 0 := by sorry
