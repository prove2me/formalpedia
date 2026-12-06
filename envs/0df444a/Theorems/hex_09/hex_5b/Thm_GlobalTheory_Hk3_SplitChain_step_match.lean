-- Prove2me | Theorems.hex_09.hex_5b.Thm_GlobalTheory_Hk3_SplitChain_step_match
-- name    : GlobalTheory.Hk3.SplitChain.step_match
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:26:47.6484+00:00
-- url     : https://prove2.me/theorems/095b6a43-264c-57be-afd2-ab0adc6524a1
-- title:
--   Split Chain: step match
-- statement:
--   The Split Chain construction uses the step match property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsSplitPrimeHeckeTransferCompositeLift.lean#L181-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsSplitPrimeHeckeTransferCompositeLift.lean#L181-L203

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
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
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

theorem GlobalTheory.Hk3.SplitChain.step_match {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} {P : Pl D.host.E} (hW : IsWeilDatumO ψ S T χS χT om)
    (hP : conjPl P ≠ P) (u : UnrPl P χS ∧ UnrPl P χT) (u' : UnrPl (conjPl P) χS ∧ UnrPl (conjPl P) χT)
    {e : AE D} {ϖ : 𝓞 D.host.E} {x : (AE D)ˣ} {t n n' : ℕ} (he : Formalism.L2.NTheta.IsIdemAt e (conjPl P))
    (h1 : ϖ ∈ (conjPl P).asIdeal) (h2 : ϖ ∉ (conjPl P).asIdeal ^ 2) (hx : (x : AE D) = e * incA D (ϖ : D.host.E) + (1 - e))
    (hS : S.rank = n) (hT : T.rank = n') (hr : n' = n + t) {q : ℕ} (hq : q = Ideal.absNorm P.asIdeal) {ν s : ℂ}
    (hν : ν = ((χS x : ℂ) * (Real.sqrt q : ℂ) ^ n)⁻¹) (hs : s = ν * ((χT x : ℂ) * (Real.sqrt q : ℂ) ^ n')) (w : ℕ → ℂ) :
    Match ψ om P (splitC n fun i => ∑ l ∈ Finset.range (n' + 1), w l * stepMat q n t ν s l i) (dualC (splitC n' w)) := by sorry
