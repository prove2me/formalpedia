-- Prove2me | solution 1 for GlobalTheory.ThK.BotReal.compactSpace_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:52:58.334331+00:00
-- url     : https://prove2.me/submissions/c824ba1b-3290-40e8-ad4b-91e138be6190

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactOpenCompactAtInfinity
import Definitions.hex_2e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepIntertwinesAction
import Definitions.hex_79.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzEqOfIntegralsEq
import Definitions.hex_08.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleDoublingPeriodFirst
import Theorems.hex_2d.hex_24.Thm_GlobalTheory_ThK_BotReal_mem_KInf
import Theorems.hex_10.hex_b2.Thm_GlobalTheory_IwasawaKAvgInt_KInfCompact_isCompact_kAt_inf
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_4e.hex_b2.Thm_GlobalTheory_StabHaar_isStab_stabK
import Theorems.hex_38.hex_71.Thm_GlobalTheory_ThK_mem_KAt_inf
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.BotReal
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.RealLift.Main
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
namespace GlobalTheory.ThK.BotReal
theorem _root_.solution {B : Base F E} {r s : ℕ} (hB : B.IsGood σ) (hX : X.IsHerm σ B r s) (h : r = 0 ∨ s = 0) :
    CompactSpace (UAtSub σ X (evI F)) := by
  have hK := GlobalTheory.StabHaar.isStab_stabK (σ := σ) B X
  have hc := GlobalTheory.IwasawaKAvgInt.KInfCompact.isCompact_kAt_inf F E σ B n X r s hB hX _ hK
  have e : (KAt (GlobalTheory.StabHaar.stabK (σ := σ) B X) (evI F) : Set (UA σ X.J)) = UAtSub σ X (evI F) := by
    ext g
    exact ⟨fun hg => hg.2, fun hg => (mem_KAt_inf hK).2 (mem_KInf hX h hg)⟩
  rw [e] at hc
  exact isCompact_iff_compactSpace.1 hc
end GlobalTheory.ThK.BotReal
