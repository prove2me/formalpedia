-- Prove2me | solution 1 for Formalism.L2.Col.nd2ChW_weil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:56:57.324114+00:00
-- url     : https://prove2.me/submissions/8e3c86a6-f0c6-4d4e-a687-bc4e00265567

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_a0.hex_27.Thm_Formalism_L2_Col_ciWeilChars_weilTied

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Host Formalism.FrobeniusOrbits
variable (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hLL : cycQ nd2N ≤ LL)
namespace Formalism.L2.Col
theorem _root_.solution (h : ToyHeckeCondition LL hLL) : (nd2ChW LL hLL h).WeilTied (toyComplexEmbedding LL hLL) (nd2Xi LL hLL) :=
  ciWeilChars_weilTied (examplePrimes_ok LL hLL) _ (toyComplexEmbedding LL hLL) _ _ (nd2Zeta_sig LL hLL) (nd2Xi LL hLL)
end Formalism.L2.Col
