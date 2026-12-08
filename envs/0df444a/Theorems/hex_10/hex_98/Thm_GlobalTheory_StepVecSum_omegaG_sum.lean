-- Prove2me | Theorems.hex_10.hex_98.Thm_GlobalTheory_StepVecSum_omegaG_sum
-- name    : GlobalTheory.StepVecSum.omegaG_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T02:24:46.273995+00:00
-- url     : https://prove2.me/theorems/10985810-43f2-52fe-9173-56689fc86a27
-- title:
--   Step Vec Sum: omega G sum
-- statement:
--   The Step Vec Sum construction uses the omega G sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitProductRescaleDisjointFinsets.lean#L72-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitProductRescaleDisjointFinsets.lean#L72-L124

import Mathlib
import Definitions.hex_2c.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_NotBadPrimeBase
import Definitions.hex_14.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepVectorLiftPairFlagLevelRealizedChain
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmul
import Definitions.hex_4d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesLocalDatumBlockTriangularLaw
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_c9.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitProductRescaleDisjointFinsets
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.Fam
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StepVecSum
open GlobalTheory.StepLaw.TypeDatum
variable {D : D7} {a b r t j : ℕ} (ha : r ≤ a) (Pg Q : Finset (Pl D.host.E)) (P : LevelP Pg r ℂ)
  (χ : ℕ → ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) (ξ χj : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ)
  (y : ∀ PP : Pl D.host.E, Matrix (Fin b) (Fin a) (kP PP))

theorem GlobalTheory.StepVecSum.omegaG_sum [Fintype P.H] (G : P.H → ∀ PP : Pl D.host.E, GL (Fin a) (kP PP))
    (hG : ∀ p, ∀ PP ∈ Pg, G p PP ∈ blockTri (blkOf r t)) (hr : ∀ p, ∀ PP : ↥Pg, upperLeftBlock ha (G p PP.1) = p.1 PP) :
    omegaG (datY a r t j ha Pg Q P χ ξ Frm.B) χj y =
      ∑ p : P.H, (((P.chi p * ∏ PP ∈ Pg, ∏ c ∈ Finset.range j, χ (c + 1) PP (dBlk (blkOf r t) (c + 1) (G p PP)))⁻¹ *
        ∏ PP ∈ Pg, χj PP (Matrix.GeneralLinearGroup.det (G p PP)) : ℂˣ) : ℂ) *
        omegaG (datY a r t j ha Pg Q (LevelP.triv Pg r ℂ) χ ξ Frm.B) χj (fun PP => y PP * (G p PP).val) := by sorry
