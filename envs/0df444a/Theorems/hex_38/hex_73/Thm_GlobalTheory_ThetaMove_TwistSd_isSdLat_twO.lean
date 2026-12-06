-- Prove2me | Theorems.hex_38.hex_73.Thm_GlobalTheory_ThetaMove_TwistSd_isSdLat_twO
-- name    : GlobalTheory.ThetaMove.TwistSd.isSdLat_twO
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:42:34.775657+00:00
-- url     : https://prove2.me/theorems/38735b08-4b0f-53a3-8dac-9c6e28310778
-- title:
--   Twist Sd: is Sd Lat tw O
-- statement:
--   The Twist Sd construction uses the is Sd Lat tw O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsSdLatTwOExpS.lean#L54-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsSdLatTwOExpS.lean#L54-L82

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_97.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnimodularLatticeLocalConjSymm
import Definitions.hex_32.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSdLatTwOExpS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
open GlobalTheory GlobalTheory.ThetaMove GlobalTheory.ThetaMove.TwistSd
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem GlobalTheory.ThetaMove.TwistSd.isSdLat_twO {N : Submodule (𝓞 E) (Sp E n)} (hN : IsSdLat N) {c : ℕ} (hc : 0 < c)
    {e : HeightOneSpectrum (𝓞 E) → ℤ} (he : ∀ Q, -1 ≤ e Q ∧ e Q ≤ 1) (hodd : ∀ Q, e (conjPrime₂ Q) = -e Q) :
    IsSdLat (twist₂ N c e) := by sorry
