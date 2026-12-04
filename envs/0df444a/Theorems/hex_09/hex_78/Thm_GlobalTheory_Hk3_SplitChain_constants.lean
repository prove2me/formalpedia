-- Prove2me | Theorems.hex_09.hex_78.Thm_GlobalTheory_Hk3_SplitChain_constants
-- name    : GlobalTheory.Hk3.SplitChain.constants
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:27:37.621308+00:00
-- url     : https://prove2.me/theorems/09782da2-3dcd-5d6f-92d9-7db725cdfa7d
-- title:
--   Split Chain: constants
-- statement:
--   The Split Chain construction uses the constants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsSplitPrimeHeckeTransferCompositeLift.lean#L265-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsSplitPrimeHeckeTransferCompositeLift.lean#L265-L298

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardKerSubspacesAndHeckePolyOfConvolution
import Definitions.hex_77.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeterssonFormProportionalClassSumAllLevelsStatement
import Definitions.hex_3f.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesPropertiesStatement
import Definitions.hex_4c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuaMatchingConjugatePrimeStatement
import Definitions.hex_bf.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuumHeckeIdentitySplitPlaceStatement
import Definitions.hex_82.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingCharactersUnramifiedOffLevelsStatement
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryGroupCharacterOfHeckeChar
import Definitions.hex_d8.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaAtOfIsEtaConj
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_22.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitPrimeHeckeTransferCompositeLift
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.SplitChain
open Formalism.L2.Col (heckePolyOf blockPoly gaussBin)
variable {D : D7}

theorem GlobalTheory.Hk3.SplitChain.constants (q r t m : ℕ) (hq : q ≠ 0) (hr : Odd r) (ht : Odd t) (hm : Even m) (a : ℕ → ℂ) (h : ℂ) (ha : ∀ i, a i ≠ 0)
    (hh : h ≠ 0) (cS cT ν s : ℕ → ℂ) (hS : ∀ i, cS i = if Odd (i + 1) then a i * h⁻¹ else a i)
    (hT : ∀ i, cT i = if Odd (i + 1) then a i else a i * h⁻¹)
    (hν : ∀ i, ν i = (cS i * (Real.sqrt q : ℂ) ^ (r + i * t))⁻¹)
    (hs : ∀ i, s i = ν i * (cT i * (Real.sqrt q : ℂ) ^ (r + (i + 1) * t))) :
    ∏ i ∈ Finset.Ico 0 m, s i = (q : ℂ) ^ (m / 2 * t) ∧ ∀ i, i < m →
      ν i * (q : ℂ) ^ (r + i * t) * ∏ l ∈ Finset.Ico (i + 1) m, s l = (a i)⁻¹ * (q : ℂ) ^ ((r + (m - 1) * t) / 2) := by sorry
