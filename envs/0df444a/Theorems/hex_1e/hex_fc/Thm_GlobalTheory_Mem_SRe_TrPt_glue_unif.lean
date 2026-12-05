-- Prove2me | Theorems.hex_1e.hex_fc.Thm_GlobalTheory_Mem_SRe_TrPt_glue_unif
-- name    : GlobalTheory.Mem.SRe.TrPt.glue_unif
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:49:52.772254+00:00
-- url     : https://prove2.me/theorems/1efc8a24-c981-5c43-9c2b-cef05961c7c6
-- title:
--   Tr Pt: glue unif
-- statement:
--   The Tr Pt construction uses the glue unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UpperLeftBlockEqOneIffOfFullRank.lean#L175-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UpperLeftBlockEqOneIffOfFullRank.lean#L175-L208

import Mathlib
import Definitions.hex_81.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodAtOfFixRed
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodAtReductionConjugatedUnitaryElement
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SurjectiveReductionOntoFiniteLevelGroup
import Definitions.hex_1d.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateMaximalCompactMemParahoricLevel
import Definitions.hex_e5.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteUnitarySelfDualFrameToBaseLatticeFra
import Definitions.hex_1f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubOneIffEntries
import Definitions.hex_f1.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CrdLatEqLatFrame
import Definitions.hex_23.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceCoverProd
import Definitions.hex_0d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRadicalSpanGMul
import Definitions.hex_e0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpperLeftBlockEqOneIffOfFullRank
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe GlobalTheory.Mem.SRe.TrPt
open Formalism.L2.SG.RowsJoinPinned (castGA)
variable {D : D7}

theorem GlobalTheory.Mem.SRe.TrPt.glue_unif (I : Formalism.MainNotions.S.AutInst) (h : I = Formalism.L2.SG.InstExistsPf.instOf D) (ιE : I.E ≃+* D.host.E)
    (hιE : ∀ x, HEq (ιE x) x) (w' : HeightOneSpectrum (𝓞 I.E)) (PP : Pl D.host.E)
    (hw' : ∀ a : 𝓞 I.E, a ∈ w'.asIdeal ↔ RingOfIntegers.mapRingEquiv ιE a ∈ PP.asIdeal)
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card (kP PP) = p) (iso : ZMod p ≃+* kP PP)
    (t : GA D (D.sp.Y 0)) (β : GL (Fin (Yc D 0).rank) (EAf D))
    (hFr : IsFrame (finE (Yc D 0) t * β) (Formalism.L2.Herm.crdLat (Yc D 0) (Yc D 0).L0))
    (hr : D.R.r ≤ (Yc D 0).rank) (hn : I.n = D.R.r) :
    ∃ b : Fin D.R.r → (Fin I.n → I.E), Formalism.L2.SG.Pf.RowDictPf.IsRedBasis0 I w' b ∧ ∀ k ∈ I.Kset, ∀ i,
      I.fmat k *ᵥ (fun l => Formalism.UG.inclE (F := I.F) (Formalism.MainNotions.S.Af I.F) (b i l)) -
        ∑ j, (((iso.symm (((redFn β PP (finE (Yc D 0)
          (t⁻¹ * ((Formalism.IndefR.RationalEmbedding.iota D).trans (castGA h.symm)).symm (1, k) * t)) : GL (Fin (Yc D 0).rank) (kP PP)) :
            Matrix (Fin (Yc D 0).rank) (Fin (Yc D 0).rank) (kP PP)) (Fin.castLE hr j) (Fin.castLE hr i))).val : ℕ) :
            I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F) • (fun l => Formalism.UG.inclE (F := I.F) (Formalism.MainNotions.S.Af I.F) (b j l)) ∈
        Formalism.MainNotions.S.lamAf (F := I.F) (Formalism.L2.SG.Pf.RowDictPf.wLat0 I w') := by sorry
