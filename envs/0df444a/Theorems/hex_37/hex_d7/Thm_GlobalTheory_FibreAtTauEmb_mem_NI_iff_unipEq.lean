-- Prove2me | Theorems.hex_37.hex_d7.Thm_GlobalTheory_FibreAtTauEmb_mem_NI_iff_unipEq
-- name    : GlobalTheory.FibreAtTauEmb.mem_NI_iff_unipEq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:48:29.527811+00:00
-- url     : https://prove2.me/theorems/37d7b03d-65ca-5ec3-bfbd-1de711b38121
-- title:
--   Fibre At Tau Emb: mem NI iff unip Eq
-- statement:
--   The Fibre At Tau Emb construction uses the mem NI iff unip Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsClosedEmbeddingRealComponentUnipotentRadical.lean#L245-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsClosedEmbeddingRealComponentUnipotentRadical.lean#L245-L256

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemOffP
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_3e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicTransportMeasureFirst
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_a9.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCMFamHost
import Definitions.hex_02.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClosedEmbeddingRealComponentUnipotentRadical
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FibreAtTauEmb
variable {D : D7}

theorem GlobalTheory.FibreAtTauEmb.mem_NI_iff_unipEq {V : HSp D} {r : ℕ} {C R : Matrix (Fin V.rank) (Fin r) D.host.E}
    {L : Matrix (Fin r) (Fin V.rank) D.host.E} (hL : L * C = 1)
    (hR : Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) C * V.gram * R = 1) (g : GA D V) :
    (GlobalTheory.CuspCompare.UnipEq (incA D) C R (Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) C * V.gram) L
      ((matHom V g).1 - 1)) ↔
    g ∈ {g : GA D V | let m : Matrix (Fin V.rank) (Fin V.rank) (AF D.host.F ⊗[D.host.F] D.host.E) := (matHom V g).1 - 1
      HMul.hMul m (C.map (incA D)) = 0 ∧
      HMul.hMul ((Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) C * V.gram).map (incA D)) m = 0 ∧
      ∀ x : Fin V.rank → D.host.E, (Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) C * V.gram).mulVec x = 0 →
        ∃ a : Fin r → AF D.host.F ⊗[D.host.F] D.host.E,
          m.mulVec (fun i => incA D (x i)) = (C.map (incA D)).mulVec a} := by sorry
