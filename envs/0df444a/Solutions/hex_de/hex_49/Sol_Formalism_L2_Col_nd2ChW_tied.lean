-- Prove2me | solution 1 for Formalism.L2.Col.nd2ChW_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:00:31.451919+00:00
-- url     : https://prove2.me/submissions/c9077c6e-dcd0-4203-8b00-fab05bab0fde

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_f9.hex_fe.Thm_Formalism_L2_Col_Chars_ofHecke_tied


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
theorem _root_.solution (h : ToyHeckeCondition LL hLL) :
    (nd2ChW LL hLL h).Tied (toyComplexEmbedding LL hLL) (fun j τ => ((nd2W LL hLL).row τ).e j) h.choose h.choose_spec.choose := by
  have t := Chars.ofHecke_tied h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2.1 h.choose_spec.choose_spec.2.2.1
    h.choose_spec.choose_spec.2.2.2
  exact ⟨fun j => ⟨(t.mu0 j).unitary, (t.mu0 j).triv, (t.mu0 j).inf, (t.mu0 j).unr, (t.mu0 j).tame, (t.mu0 j).atg⟩, t.muVal, t.etaT,
    t.etaVal⟩
end Formalism.L2.Col
