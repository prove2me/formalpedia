-- Prove2me | Theorems.hex_14.hex_64.Thm_P2M_GlobalTheory_SiegSharpCover_powBase___1bc4b9f50be0
-- name    : P2M_GlobalTheory_SiegSharpCover_powBase___1bc4b9f50be0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:41:56.871556+00:00
-- url     : https://prove2.me/theorems/14645153-cfa5-5269-9781-ec5872783909
-- title:
--   P2 M Global Theory Sieg Sharp Cover pow Base   1bc4b9f50be0: P2 M Global Theory Sieg Sharp Cover pow Base   1bc4b9f50be0
-- statement:
--   The P2 M Global Theory Sieg Sharp Cover pow Base   1bc4b9f50be0 construction uses the P2 M Global Theory Sieg Sharp Cover pow Base   1bc4b9f50be0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSharpGen.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSharpGen.lean#L26-L28

import Mathlib
import Definitions.hex_14.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsSharpAndPrim
import Definitions.hex_ec.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPolAVHypSRetract
import Definitions.hex_6f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelObjectLoweredLevel
import Definitions.hex_6a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SiegelSmoothOfRelativeDimensionCharZero
import Definitions.hex_2e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothProjectiveStalkFactorial
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_79.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TheoremOfCubePolAbelianScheme
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSharpGen
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.SiegLev GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.SiegSharpCover

theorem P2M_GlobalTheory_SiegSharpCover_powBase___1bc4b9f50be0 {d m : ℕ} (hm : m ≠ 0) (hd : d ≠ 0) :
    ((powBase hm hd).ζ : cycAway (d * m)) = zetaAway (d * m) ^ m := by sorry

alias «GlobalTheory».«SiegSharpCover».«powBase_ζ» := P2M_GlobalTheory_SiegSharpCover_powBase___1bc4b9f50be0
