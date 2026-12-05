-- Prove2me | Theorems.hex_3c.hex_88.Thm_GlobalTheory_SplitAdjBound_adjCo_gen
-- name    : GlobalTheory.SplitAdjBound.adjCo_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:02:15.463614+00:00
-- url     : https://prove2.me/theorems/3c88b68d-1ebe-5d04-91cf-1432350e7180
-- title:
--   Split Adj Bound: adj Co gen
-- statement:
--   The Split Adj Bound construction uses the adj Co gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitPlaceAdjointMatrixHomLatticeBoundedConjugat.lean#L47-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitPlaceAdjointMatrixHomLatticeBoundedConjugat.lean#L47-L72

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_79.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitProjAdeleComponentChartProperties
import Definitions.hex_61.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceColumnMemCompletedLatticeIffFrameIntegStatement
import Definitions.hex_52.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjPartMemCompletedSelfDualLatticeIffSplitPlaceStatement
import Definitions.hex_ba.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChart
import Definitions.hex_a7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjMemCompletedLatticeIffDualSplitPlace
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_9a.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceAdjointMatrixHomLatticeBoundedConjugat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SplitAdjBound
variable {D : D7}

theorem GlobalTheory.SplitAdjBound.adjCo_gen {v : FinPl D} (φ : SplitProj D v)
    (hA : ∀ y : AF D.host.F, rdA φ (algebraMap (AF D.host.F) (AE D) y) = evalV D.host.F v (sndA D.host.F y))
    (hQ : ∀ x : D.host.E, rdA φ (incA D x) = rdQ φ x)
    (S T : HSp D) (BS : GL (Fin S.rank) (Fv D.host.F v)) (BT : GL (Fin T.rank) (Fv D.host.F v))
    (α : Af D.host.F) (a : D.host.E) (s : Fin S.rank → D.host.E) (t : Fin T.rank → D.host.E) (i : Fin S.rank)
    (j : Fin T.rank) :
    adjCo φ S T BS BT (Matrix.of fun i j => (pairA D.host.F 0 α) ⊗ₜ[D.host.F] (a * t i * ∑ k, star (s k) * S.gram k j))
        i j =
      evalV D.host.F v α * rdQ φ (star a) * (((BS⁻¹).1 *ᵥ fun k => rdQ φ (s k)) i) *
        (((fun l => rdQ φ (star (t l))) ᵥ* (T.gram.map (rdQ φ) * BT.1)) j) := by sorry
