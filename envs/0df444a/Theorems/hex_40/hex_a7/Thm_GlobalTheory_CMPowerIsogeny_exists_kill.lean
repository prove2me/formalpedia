-- Prove2me | Theorems.hex_40.hex_a7.Thm_GlobalTheory_CMPowerIsogeny_exists_kill
-- name    : GlobalTheory.CMPowerIsogeny.exists_kill
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:05:58.915062+00:00
-- url     : https://prove2.me/theorems/40a73aa1-9d3a-5c8f-9f86-cbe13536e30e
-- title:
--   CMPower Isogeny: exists kill
-- statement:
--   The CMPower Isogeny construction uses the exists kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralLatticeLAdicReduction.lean#L104-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralLatticeLAdicReduction.lean#L104-L117

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_f2.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ConjugateOrderData
import Definitions.hex_3f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPlaceRing
import Definitions.hex_83.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SzPeriodsOfTangent
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyOfForall
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_ec.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeMapGivesHomomorphism
import Definitions.hex_23.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOfSurjectiveOnPoints
import Definitions.hex_a3.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyFiniteFlat
import Definitions.hex_f5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLatticeOrderCoprimeIndex
import Definitions.hex_56.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralLatticeLAdicReduction
import Theorems.hex_7f.hex_ce.Thm_GlobalTheory_AbLaw_CechOne_exists_kill
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatModel
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsClassZetaVals c_vp cE_vp a0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CMPowerIsogeny

theorem GlobalTheory.CMPowerIsogeny.exists_kill (A B : CategoryTheory.Over (Sp ℂ)) [GrpObj A] [GrpObj B] (hA : IsAbelianScheme A) (hB : IsAbelianScheme B)
    (ψ : A ⟶ B) [IsMonHom ψ] [IsFinite ψ.left] :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ (T : CategoryTheory.Over (Sp ℂ)) (x : T ⟶ A), x ≫ ψ = 1 → x ^ n = 1 := by sorry
