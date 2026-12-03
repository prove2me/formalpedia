-- Prove2me | solution 1 for Formalism.L2.Col.SplitOff.conjP_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:01:33.296194+00:00
-- url     : https://prove2.me/submissions/c46a497a-353f-4bd4-95c2-7eb562c5561b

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
theorem _root_.solution {S0 : Set (HeightOneSpectrum (𝓞 E))} (P : SplitOff S0) : conjPrime₂ P.1 ≠ P.1 :=
  fun h => P.2.1 (by rw [conjIdeal_asIdeal, h])
end SplitOff
end Formalism.L2.Col
