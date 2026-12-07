-- Prove2me | Theorems.hex_44.hex_5c.Thm_GlobalTheory_LvT_TrueStep0_valAt_eCls0
-- name    : GlobalTheory.LvT.TrueStep0.valAt_eCls0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:51:27.553473+00:00
-- url     : https://prove2.me/theorems/445c076c-6d3f-534c-8416-acfef43303df
-- title:
--   True Step0: val At e Cls0
-- statement:
--   The True Step0 construction uses the val At e Cls0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TwistedChainInitialLatticeCompatibleTrueColumns.lean#L20-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TwistedChainInitialLatticeCompatibleTrueColumns.lean#L20-L48

import Mathlib
import Definitions.hex_ff.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MoveStep
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_24.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedChainInitialLatticeCompatibleTrueColumns
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.TrueLaws
noncomputable section
attribute [local instance] GlobalTheory.Mem.Col2.starE
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.TrueStep0
open GlobalTheory.LvT.StartTie GlobalTheory.Mem.Col2.ClsZero
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} {I : TC B X}

theorem GlobalTheory.LvT.TrueStep0.valAt_eCls0 (hI : I.Ok) (l : I.Laws) (u : B.Word) (a : I.ι)
    (φ : (I.stp u I.mu0 0).Cl → Fr B.fields.emb B.embLL (B.R.N 0) → ℂ)
    (b : (I.stp u I.mu0 0).β) (b' : (I.stp u a 0).β) (p : (I.stp u I.mu0 0).D b) (p' : (I.stp u a 0).D b')
    (h : p.1.1.deco = p'.1.1.deco) :
    valAt (I.stp u a 0) B.fields.emb B.embLL (fun c => φ ((I.eCls0 l u a).symm c)) b' p' =
      valAt (I.stp u I.mu0 0) B.fields.emb B.embLL φ b p := by sorry
