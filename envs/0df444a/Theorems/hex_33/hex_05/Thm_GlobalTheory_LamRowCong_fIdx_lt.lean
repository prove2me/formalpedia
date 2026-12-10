-- Prove2me | Theorems.hex_33.hex_05.Thm_GlobalTheory_LamRowCong_fIdx_lt
-- name    : GlobalTheory.LamRowCong.fIdx_lt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T14:30:06.941741+00:00
-- url     : https://prove2.me/theorems/33059402-6c1b-54d8-9b8e-7ce1843d639c
-- title:
--   Lam Row Cong: f Idx lt
-- statement:
--   The Lam Row Cong construction uses the f Idx lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RowCharacterIdAddQSmulLatticePreservingEqOne.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RowCharacterIdAddQSmulLatticePreservingEqOne.lean#L83-L85

import Mathlib
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedK1BlockDecomposition
import Definitions.hex_d7.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowCharacterIdAddQSmulLatticePreservingEqOne
import Theorems.hex_0e.hex_e7.Thm_PI_OneCosetSharp_W_C2_fIdx_lt
import Theorems.hex_37.hex_88.Thm_PI_TwistedEisensteinNonvanishing_W_fIdx_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.LamRowCong
open GlobalTheory.TopStep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)}

theorem GlobalTheory.LamRowCong.fIdx_lt {k₀ c n p : ℕ} (hk : k₀ ≤ n) (hp : p < n + c) : LocE.fIdx k₀ c n p < n + c := by sorry
