-- Prove2me | Theorems.hex_0c.hex_91.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pg_sameMore
-- name    : Formalism.L2.GlobalTheoryTheory.Loss.pg_sameMore
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:32:21.00991+00:00
-- url     : https://prove2.me/theorems/0c9195ca-a14b-440f-8f30-4c73f4aa2246
-- title:
--   Loss: pg same More
-- statement:
--   The Loss construction uses the pg same More property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L409-L429
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L409-L429

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds

theorem Formalism.L2.GlobalTheoryTheory.Loss.pg_sameMore (K : G.Consts) (A A' : GAll) (hR : A.D.R = A'.D.R)
    (hTT : A.D.host.TT.image Formalism.HC.Frame.A.val = A'.D.host.TT.image Formalism.HC.Frame.A.val)
    (hcls : A.D.host.cls = A'.D.host.cls) (hhP : ∀ p, (A.D.hPf p).val = (A'.D.hPf p).val)
    (hsc : A.L.sc = A'.L.sc)
    (hbs : ∀ (h t : GC.HH A.D) (h' t' : GC.HH A'.D), h.val = h'.val → t.val = t'.val →
      (A.X.bs h t).val = (A'.X.bs h' t').val) (p n : ℕ) :
    (GC.Cand A.D A.L K p ↔ GC.Cand A'.D A'.L K p) ∧
    (GC.Good A.X p (A.X.bs (GC.stepP A.D p) (A.D.R.ofNat n)) ↔
      GC.Good A'.X p (A'.X.bs (GC.stepP A'.D p) (A'.D.R.ofNat n))) ∧
    addOrderOf (GC.hP A.D p) = addOrderOf (GC.hP A'.D p) ∧
    GC.rhoB A.D K A.L.sc = GC.rhoB A'.D K A'.L.sc := by sorry
