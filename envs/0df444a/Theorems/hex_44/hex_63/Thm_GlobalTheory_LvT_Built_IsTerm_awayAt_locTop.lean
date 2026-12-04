-- Prove2me | Theorems.hex_44.hex_63.Thm_GlobalTheory_LvT_Built_IsTerm_awayAt_locTop
-- name    : GlobalTheory.LvT.Built.IsTerm.awayAt_locTop
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:06:15.275223+00:00
-- url     : https://prove2.me/theorems/4463fc5f-db6e-598c-8f6d-db530ffad01e
-- title:
--   Is Term: away At loc Top
-- statement:
--   The Is Term construction uses the away At loc Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/BadPrimeNormPrimeNeLevelPrime.lean#L88-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/BadPrimeNormPrimeNeLevelPrime.lean#L88-L151

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfMemZmu
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_46.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeUnit
import Definitions.hex_cc.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationFinOrderApply
import Definitions.hex_82.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnfoldingIsGoodCyclotomicInvariantReferenceLatti
import Definitions.hex_60.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_VolqExistsPow
import Definitions.hex_6d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntOfHomAt
import Definitions.hex_21.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfPow
import Definitions.hex_29.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BadPrimeNormPrimeNeLevelPrime
import Theorems.hex_6f.hex_6b.Thm_Formalism_UG_Final_HeckeUnit
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.IsTerm
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built
open GlobalTheory.ColPeriod GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))}
  {G : ChGlob X R.m} {m2 : ℕ} {u : Pr.Word}

theorem GlobalTheory.LvT.Built.IsTerm.awayAt_locTop (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) (hS : Pr.T u ∈ S) (hL : L.Ok Ch sel mu cst G m2)
    (P : rowSG Pr sel mu) (w : HeightOneSpectrum (𝓞 X.K)) (hw : ((Pr.T u : ℕ) : 𝓞 X.K) ∈ w.asIdeal) {j : ℕ} (hj : j = R.m)
    (p : ChPt (R := R) sel mu u (m2 + 1)) {Y : Set (Sp X.E (R.N (m2 + 1)))} (hY : Y ∈ ybSet sel mu cst p.deco.1.N) :
    AwayAt P.1 w cst.B (stdLat X.E _) (stdLat X.E (R.N j)) fun x =>
      TopStep.locTop Ch sel mu cst m2 P (castSp X.E (congrArg R.N hj) ∘ₗ x) ((frsF sel mu p P).symm (repY Y)) := by sorry
