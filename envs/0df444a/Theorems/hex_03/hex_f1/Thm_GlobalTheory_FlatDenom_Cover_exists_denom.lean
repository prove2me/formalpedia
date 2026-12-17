-- Prove2me | Theorems.hex_03.hex_f1.Thm_GlobalTheory_FlatDenom_Cover_exists_denom
-- name    : GlobalTheory.FlatDenom.Cover.exists_denom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:15:47.367983+00:00
-- url     : https://prove2.me/theorems/03f146a6-6992-553a-8066-39a37b4ae9f1
-- title:
--   Cover: exists denom
-- statement:
--   The Cover construction uses the exists denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OpenImmersionCompStructureEqGeneric.lean#L729-L839
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OpenImmersionCompStructureEqGeneric.lean#L729-L839

import Mathlib
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrPtOfClosedPoint
import Definitions.hex_12.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartStatementHolds
import Definitions.hex_5b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPointFactorsOpenImmersion
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelChangeMap
import Definitions.hex_b1.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulipointLiftToFinerLevelCompleteDVR
import Definitions.hex_52.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodLevelMultipleSameAdelicPart
import Definitions.hex_2b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralFramedPointBaseChangeStable
import Definitions.hex_9b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompactifiedModuliPartOne
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_f6.hex_ae.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExtPtUnique
import Definitions.hex_07.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenImmersionCompStructureEqGeneric
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e2.hex_3d.Thm_Formalism_HN_PlaceLattice_exists_denom
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_dc.hex_cc.Thm_GlobalTheory_AdLat_OpenLat_exists_denom
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_d6.hex_f1.Thm_GlobalTheory_GenericLB_exists_denom
import Theorems.hex_3a.hex_fc.Thm_GlobalTheory_HeckeVal_exists_denom
import Theorems.hex_5c.hex_6d.Thm_GlobalTheory_IntegralCombination_exists_denom
import Theorems.hex_67.hex_ac.Thm_GlobalTheory_NormOneChar_exists_denom
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.FlatCore GlobalTheory.LineNorm GlobalTheory.FlatModel
open GlobalTheory.FlatDenom
noncomputable section
open GlobalTheory GlobalTheory.FlatDenom GlobalTheory.FlatDenom.Cover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l l' : Level H} {Xo : Moduli Dw l} {Xo' : Moduli Dw l'} {c : Coeff l} {c' : Coeff l'}
  (Y : Model Xo' c' (algebraMap (𝓞 c'.F) c'.F)) (r : Xo'.XF c' ⟶ Xo.XF c)
  (ν : SABMap Y.oF.t Xo.univ.t (r ≫ pullback.fst _ _))
omit Y r ν
set_option maxHeartbeats 1000000

theorem GlobalTheory.FlatDenom.Cover.exists_denom (hpq : 1 ≤ Dw.p + Dw.q) (hA : l.A = 1) (Z : Comp Xo c)
    {f : Rul Xo c} {σ₁ σ₂ : E →+* ℂ} (hL : DetLaw Z f σ₁ σ₂)
    (hbd : ∀ (T : CDVR) (io : c.F →+* T.Fr) (y₀ : IntFr Xo c T io), (∀ a, a ≠ 0 → vV T.V (io a) = 0) →
      (letI := io.toAlgebra; LiesOn Z y₀.1) → evI y₀ f ∈ (algebraMap T.V T.Fr).range) :
    ∃ m : ℕ, 0 < m ∧ ∀ la, ∀ v ∈ valOn Z la, 0 ≤ v ((m : c.F) • f) := by sorry
