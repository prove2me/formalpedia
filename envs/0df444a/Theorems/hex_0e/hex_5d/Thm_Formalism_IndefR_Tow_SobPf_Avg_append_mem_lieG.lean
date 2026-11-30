-- Prove2me | Theorems.hex_0e.hex_5d.Thm_Formalism_IndefR_Tow_SobPf_Avg_append_mem_lieG
-- name    : Formalism.IndefR.Tow.SobPf.Avg.append_mem_lieG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:31:39.46992+00:00
-- url     : https://prove2.me/theorems/0e5defb2-4370-5b47-8051-24412d5400f8
-- title:
--   Avg: append mem lie G
-- statement:
--   The Avg construction uses the append mem lie G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/PdsEqIteratedFDeriv.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/PdsEqIteratedFDeriv.lean#L45-L51

import Definitions.hex_f2.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_IsUnitDetOfCartan
import Definitions.hex_6d.hex_b9.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_PdsEqIteratedFDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult
  MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf Formalism.IndefR.Tow.SobPf.Avg
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem Formalism.IndefR.Tow.SobPf.Avg.append_mem_lieG {G : Matrix (Fin n) (Fin n) ℂ} {d d' : ℕ} {X : Fin d → Matrix (Fin n) (Fin n) ℂ}
    {Y : Fin d' → Matrix (Fin n) (Fin n) ℂ} (hX : ∀ i, X i ∈ lieG G) (hY : ∀ i, Y i ∈ lieG G) :
    ∀ i, Fin.append X Y i ∈ lieG G := by sorry
