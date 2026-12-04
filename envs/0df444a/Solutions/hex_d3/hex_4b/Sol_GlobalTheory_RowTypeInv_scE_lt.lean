-- Prove2me | solution 1 for GlobalTheory.RowTypeInv.scE_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:45:26.296253+00:00
-- url     : https://prove2.me/submissions/f4933580-0bc9-4d30-a948-e89bcc6825af

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_35.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open GlobalTheory
open GlobalTheory.RowTypeInv
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
namespace GlobalTheory.RowTypeInv
theorem _root_.solution (n : ℕ) (ex : ℕ → ℕ) (l : ℕ) (hl : l < n) : scE n ex l = 0 := if_pos hl
end GlobalTheory.RowTypeInv
