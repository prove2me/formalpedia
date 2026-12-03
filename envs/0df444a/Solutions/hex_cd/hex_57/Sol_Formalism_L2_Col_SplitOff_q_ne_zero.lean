-- Prove2me | solution 1 for Formalism.L2.Col.SplitOff.q_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:01:08.164024+00:00
-- url     : https://prove2.me/submissions/fc380d79-b4b3-4b66-bdb8-3197919ec8e0

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col
namespace SplitOff
theorem _root_.solution {S0 : Set (HeightOneSpectrum (𝓞 E))} (P : SplitOff S0) : P.q ≠ 0 := by
  have : Finite (𝓞 E ⧸ P.1.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ P.1.ne_bot
  exact Nat.card_pos.ne'
end SplitOff
end Formalism.L2.Col
