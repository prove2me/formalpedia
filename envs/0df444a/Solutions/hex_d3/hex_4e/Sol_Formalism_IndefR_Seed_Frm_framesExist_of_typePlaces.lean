-- Prove2me | solution 1 for Formalism.IndefR.Seed.Frm.framesExist_of_typePlaces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:06:24.673372+00:00
-- url     : https://prove2.me/submissions/8cf02b51-7747-44c6-a1fa-acc9aa781dcb

import Definitions.hex_11.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_NormalFrame0
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Theorems.hex_a4.hex_fe.Thm_Formalism_IndefR_Seed_Frm_framesExist_of_open
import Theorems.hex_6e.hex_c1.Thm_Formalism_IndefR_Seed_Frm_T_notMem_of_typePlaces

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links
open Formalism.IndefR.Mi IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.Frm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Seed.Frm
theorem _root_.solution {T : Type} {pb : Fin 2 → 𝓞 D.host.E} (Pg Sd : Finset (Pl D.host.E))
    (Q : T → Finset (Pl D.host.E)) (hPg : Formalism.IndefR.Lev.IsTypePlaces (D := D) D.host.g pb Pg)
    (h : ∃ (e ev : ∀ j : ℕ, ℕ → Fin (D.sp.Y j).rank → D.host.E) (z : ∀ j : ℕ, Fin (D.sp.Y j).rank → D.host.E)
      (κ : ℕ → ℕ → D.host.E) (s : ℕ → D.host.E),
      (∀ j, 1 ≤ j → j < D.R.m → IsHyperbolicFrameAt e ev z j) ∧ (∀ j, 1 ≤ j → ∀ i, κ j i ≠ 0) ∧ (∀ j, 1 ≤ j → s j ≠ 0) ∧
      (∀ PP ∈ Pg, ∀ j, 1 ≤ j → j < D.R.m → ∀ i < D.R.m - 1 - j, PP.valuation D.host.E (nfScal κ s j i) = 1) ∧
      LatFramesExist Pg Sd Q e ev z κ s) : FramesExist D Pg Sd Q :=
  framesExist_of_open Pg Sd Q (T_notMem_of_typePlaces hPg) h
end Formalism.IndefR.Seed.Frm
