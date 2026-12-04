-- Prove2me | solution 1 for GlobalTheory.OrbitDoubleCount.transporter_isEmpty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:28:44.405176+00:00
-- url     : https://prove2.me/submissions/21b68f2c-1da0-40be-ae23-649bda39273a

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_7a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightedFibreSumsEq
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial
open GlobalTheory
open GlobalTheory.OrbitDoubleCount
namespace GlobalTheory.OrbitDoubleCount
theorem _root_.solution {Γ Y : Type} [Group Γ] [MulAction Γ Y] (u v : Y)
    (h : u ∉ MulAction.orbit Γ v) : IsEmpty {γ : Γ // γ • u = v} :=
  ⟨fun γ => h ⟨γ.1⁻¹, by
    show γ.1⁻¹ • v = u
    rw [inv_smul_eq_iff]; exact γ.2.symm⟩⟩
end GlobalTheory.OrbitDoubleCount
