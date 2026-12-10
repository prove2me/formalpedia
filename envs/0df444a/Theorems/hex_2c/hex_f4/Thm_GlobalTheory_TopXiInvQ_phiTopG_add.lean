-- Prove2me | Theorems.hex_2c.hex_f4.Thm_GlobalTheory_TopXiInvQ_phiTopG_add
-- name    : GlobalTheory.TopXiInvQ.phiTopG_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T09:27:18.530072+00:00
-- url     : https://prove2.me/theorems/2cf41fff-93a9-5aaa-99e5-be2f19ec5c0f
-- title:
--   Top Xi Inv Q: phi Top G add
-- statement:
--   The Top Xi Inv Q construction uses the phi Top G add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LastStepDatumInvariantCBHomTwistPrimes.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LastStepDatumInvariantCBHomTwistPrimes.lean#L15-L24

import Mathlib
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Definitions.hex_6c.hex_64.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwChainWtSharpDivDe
import Definitions.hex_f5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumInvariantCBHomTwistPrimes
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col NumberField IsDedekindDomain Classical
noncomputable section
open GlobalTheory GlobalTheory.TopXiInvQ
open Formalism.L2.Col.LocE Formalism.L2.Col.Loc GlobalTheory.GO

theorem GlobalTheory.TopXiInvQ.phiTopG_add {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
    (sharp : Bool) (i : ℕ) (hc : cOf R i = 0) (P : HeightOneSpectrum (𝓞 X.E))
    (x z : HomE X.E (R.N i + cOf R i) ((R.N (i + 1) - 1) + 0))
    (hz : ∀ s l, IntAt P (z (Pi.single s 1) l / (qOf P : X.E))) :
    PhiTopG Ch mu sharp i (i + 1) (R.N (i + 1)) P (x + z) = PhiTopG Ch mu sharp i (i + 1) (R.N (i + 1)) P x := by sorry
