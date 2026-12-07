-- Prove2me | solution 1 for GlobalTheory.KeepLevel.keepsLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:08:07.889438+00:00
-- url     : https://prove2.me/submissions/0750a64e-0c44-470f-b169-34b3481a2faa

import Mathlib
import Definitions.hex_0e.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsAdelicChain
import Definitions.hex_17.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftSchurMultiplierCompatibility
import Definitions.hex_79.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ActEqTranslate
import Definitions.hex_52.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PostOnGaLMemGoodPart
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepVectorLiftPairFlagLevelRealizedChainStatement
import Definitions.hex_50.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodProjectorLevelMultiplicitySpaceMemGoodRows
import Theorems.hex_f5.hex_d6.Thm_GlobalTheory_KeepLevel_ioY_mem
import Theorems.hex_13.hex_17.Thm_GlobalTheory_KeepLevel_goodProjector_levelMultiplicitySpace_mem_goodRows
import Theorems.hex_9f.hex_7d.Thm_GlobalTheory_KeepLevel_topLift_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_48.hex_c4.Thm_GlobalTheory_Mem_Th_MultTie_ioY_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR
  Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.KeepLevel
open GlobalTheory.Mem GlobalTheory.Mem.Th GlobalTheory.ChainEquiv
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
namespace GlobalTheory.KeepLevel
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A) (b : Bool), GlobalTheory.Published.CuspRapidDecay → R.toLevCh.Is A.μ0 → R.IsGrp F → R.IsModels → R.IsChain → GlobalTheory.Mem.Th.KeepsLevel R F b := by
  intro D G _ _ Pl0 T A Ks _ _ _ R F b hD hl hg hM hc t
  exact ⟨fun U hU => goodProjector_levelMultiplicitySpace_mem_goodRows hl hM.inf hg.record _ t (ioY_mem hD hl hM.inf hM.νY hM.νY' hc _ t 0 D.R.two_le_m U hU),
    fun j _ hj U hU => ioY_mem hD hl hM.inf hM.νY hM.νY' hc _ t j hj U hU,
    fun f hf => topLift_mem hD hl hg.red_R hM hc _ _ t f hf⟩
end GlobalTheory.KeepLevel
