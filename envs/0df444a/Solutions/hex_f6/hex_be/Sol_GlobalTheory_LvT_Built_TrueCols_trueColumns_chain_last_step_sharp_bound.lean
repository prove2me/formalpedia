-- Prove2me | solution 1 for GlobalTheory.LvT.Built.TrueCols.trueColumns_chain_last_step_sharp_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:27:35.526328+00:00
-- url     : https://prove2.me/submissions/55f4418b-f98b-4468-83ce-876d680c2a13

import Mathlib
import Definitions.hex_ff.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MoveStep
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SharpBoundStabilityLatticeColumnChain
import Definitions.hex_a6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ColumnWeightTwisted
import Definitions.hex_60.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TupleChainSharpColumnValuationOfTwisted
import Definitions.hex_33.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FivePointLawsTrueChainsStatement
import Definitions.hex_ec.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedChainInitialLatticeCompatibleTrueColumnsStatement
import Definitions.hex_36.hex_88.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueColumnsRowSharpBounds
import Theorems.hex_6b.hex_cb.Thm_Formalism_FrobeniusOrbits_Galois_finrank_cmField
import Theorems.hex_cc.hex_c9.Thm_Formalism_FrobeniusOrbits_finrank_cmField
import Theorems.hex_ba.hex_17.Thm_Formalism_HC_HostAx_finrank_cmField
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_04.hex_2c.Thm_GlobalTheory_LvT_Built_Assemble_sharpBound_stability_latticeColumnChain
import Theorems.hex_6e.hex_e6.Thm_GlobalTheory_LvT_WtSign_wtSigns_assemble_iff
import Theorems.hex_6e.hex_d8.Thm_GlobalTheory_T_fivePointLaws_trueChains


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
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.TrueCols
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} {I : TC B X}
namespace GlobalTheory.LvT.Built.TrueCols
theorem _root_.solution (h : I.Ok) (hJ : I.JetsIn) (hS : GlobalTheory.LvT.WtSign.BaseSigns B) (l : I.Laws) (l0 : I.Law0 l)
    (Z : TC.Later B (I.cols l)) (u : (I.rec7 l Z).what₂.Word) (a : I.ι) : Conclusion5Sharp (tw (I.tw l l0 Z) u a) := by
  obtain ⟨Bd, hch, hsp, hse, hk, hBd⟩ := GlobalTheory.T.fivePointLaws_trueChains B X I h hJ l l0 Z u a
  have hT : Module.finrank ℚ Bd.E * (I.rec7 l Z).R.N (I.rec7 l Z).R.m + 1 < Bd.J.T := by
    subst hBd
    show Module.finrank ℚ B.host.E * B.R.N B.R.m + 1 < B.T u
    have h1 := X.a_gt
    have h2 := X.T_gt u
    have hf : Module.finrank ℚ B.host.E = 2 * B.R.f := by
      rw [B.host.finrank_cmField, Formalism.BasicNotions.Ranks.f, Formalism.BasicNotions.Ranks.n]
      ring
    rw [hf]
    have h3 : ((2 * B.R.f * B.R.N B.R.m + 1 : ℕ) : ℝ) < (B.T u : ℝ) := lt_trans h1 h2
    exact_mod_cast h3
  have hW : TwColumn.WtSigns Bd.ch :=
    (GlobalTheory.LvT.WtSign.wtSigns_assemble_iff B (I.cols l) Z.W Z.V Z.S Z.N Z.G u Bd.ch).2 hS
  have := (GlobalTheory.LvT.Built.Assemble.sharpBound_stability_latticeColumnChain (I.rec7 l Z) u Bd hsp hse hk hT hW).1
  rwa [hch] at this
end GlobalTheory.LvT.Built.TrueCols
