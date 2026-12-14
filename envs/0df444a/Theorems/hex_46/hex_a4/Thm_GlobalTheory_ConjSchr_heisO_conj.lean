-- Prove2me | Theorems.hex_46.hex_a4.Thm_GlobalTheory_ConjSchr_heisO_conj
-- name    : GlobalTheory.ConjSchr.heisO_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:28:45.127747+00:00
-- url     : https://prove2.me/theorems/46a4126e-0975-5768-bb1d-e9cf01ed2fb7
-- title:
--   Conj Schr: heis O conj
-- statement:
--   The Conj Schr construction uses the heis O conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerModelComplexConjugateNegForm.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerModelComplexConjugateNegForm.lean#L32-L36

import Mathlib
import Definitions.hex_9d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApprox
import Definitions.hex_fb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaHeisenbergConjugationNegHermitianSpace
import Definitions.hex_e3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridCoreIffFirstRowExtByZero
import Definitions.hex_e7.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerModelComplexConjugateNegForm
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_a4.hex_cc.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_cjF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 lamOf Th La Iop Qbar lamC)
open Formalism.MainNotions.StandardLatticesGL3 (TT stdL pt oddE0 Wd La0 Crv inc OhE IntU)
open GlobalTheory.NormSum (Pair intG)
open GlobalTheory.FunObj.SqNum (hatId CongOne skewLat unitBlock cosetVec)
open GlobalTheory.NormExact (Reads Setup IsFinIdl HasFinPart finPt)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (InId IsUnitDet unitChar stdFst)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdRead
noncomputable section
open GlobalTheory GlobalTheory.ConjSchr
variable {D : D7}

theorem GlobalTheory.ConjSchr.heisO_conj {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) (S T : HSp D) (x : WO S T)
    (g : WO S T → ℂ) :
    heisO ψ S T x (cjF g) = cjF (heisO ψ (GlobalTheory.ChiGrid.negSp S) T x g) := by sorry
