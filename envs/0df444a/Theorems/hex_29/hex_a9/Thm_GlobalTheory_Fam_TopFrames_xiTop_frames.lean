-- Prove2me | Theorems.hex_29.hex_a9.Thm_GlobalTheory_Fam_TopFrames_xiTop_frames
-- name    : GlobalTheory.Fam.TopFrames.xiTop_frames
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-17T23:48:13.823612+00:00
-- url     : https://prove2.me/theorems/29a9ae17-ad58-55ce-b995-7ec2ecf14d45
-- title:
--   Top Frames: xi Top frames
-- statement:
--   The Top Frames construction uses the xi Top frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/XiStdEqConstMulLocXi.lean#L71-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/XiStdEqConstMulLocXi.lean#L71-L80

import Mathlib
import Definitions.hex_10.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_XiStd
import Definitions.hex_f9.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LiftNearOne
import Definitions.hex_d0.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIdemSumLeft
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntIffFrame
import Definitions.hex_08.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CongruenceUnipotentMatrixReduction
import Definitions.hex_c5.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSymmetricDataConductorOne
import Definitions.hex_4f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemIdAtOfSupp
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_89.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChartNonempty
import Definitions.hex_f2.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistPrimesAwayLevelAndTypePrimes
import Definitions.hex_5e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NonemptyColCh
import Definitions.hex_18.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OneSubIdemQMulSelf
import Definitions.hex_d7.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_XiStdEqConstMulLocXi
import Theorems.hex_d1.hex_c8.Thm_Formalism_FourierDecayAlt_P_BranchingSystems_Sys_box
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_c4.hex_08.Thm_GlobalTheory_Segre_Embeds_box
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.TopCongr GlobalTheory.LocMod
open GlobalTheory GlobalTheory.Fam GlobalTheory.Fam.TopFrames
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.Fam.TopFrames.xiTop_frames [MeasurableSpace k] [BorelSpace k] {ν : Measure k} (hν : IsUnitVol ν) {s κ : ℕ} (S : SymData k s κ)
    (t : Type) [Fintype t] [DecidableEq t] {a b : ℕ} (FS : Frame k a (XIx (Fin κ) t (s + 1)))
    (FT : Frame k b (Ix (Fin κ ⊕ Fin (s + 1)) t (s + 2) ⊕ Unit)) (hS : IntM FS.γ) (hT : IntM FT.γ) {β M} (hβ : MaxM (β - FS.β))
    (hM : MaxM (M - FT.β)) (z : Matrix (Fin b) (Fin a) k) {x} (hx : M * x = z * β) :
    (S.T t).xiTop (box _ (1 : kˣ)) S.ψ ν (-1) (Submodule.Quotient.mk (S.y0 t)) (FT.γ * z * FS.β) =
      (S.T t).xiTop (box _ (1 : kˣ)) S.ψ ν (-1) (Submodule.Quotient.mk (S.y0 t)) x := by sorry
