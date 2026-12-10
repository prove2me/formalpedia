-- Prove2me | solution 1 for Formalism.L2.Col.tfFinite_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T08:13:04.333693+00:00
-- url     : https://prove2.me/submissions/5068993a-8476-4ff2-8cb8-2bda23bc51b6

import Definitions.hex_42.hex_22.Def_Formalism_LocalToGlobal_Columns_ChainFrmOk
import Definitions.hex_04.hex_da.Def_Formalism_LocalToGlobal_Columns_ThetaOpenTwLevQ
import Definitions.hex_40.hex_d2.Def_Formalism_LocalToGlobal_Columns_ChainTwTop
import Definitions.hex_81.hex_f6.Def_Formalism_LocalToGlobal_Columns_ChainTwFin
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ} (P : HeightOneSpectrum (𝓞 E)) (N : ℕ)
namespace Formalism.L2.Col
theorem _root_.solution (hN : 0 < N) : Finite (𝓞 E ⧸ P.asIdeal ^ N) := by
  have hPN : P.asIdeal ^ N ≠ ⊥ := pow_ne_zero _ P.ne_bot
  first
    | exact @Finite.of_fintype _ (Ideal.fintypeQuotientOfFreeOfNeBot _ hPN)
    | exact Ideal.finiteQuotientOfFreeOfNeBot _ hPN
end Formalism.L2.Col
