-- Prove2me | Theorems.hex_33.hex_dd.Thm_Formalism_IndefR_Seed_Frm_framesExist_of
-- name    : Formalism.IndefR.Seed.Frm.framesExist_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:15:38.04532+00:00
-- url     : https://prove2.me/theorems/33dd9eb0-61ef-54ef-b890-1ca49ddd4236
-- title:
--   Frm: frames Exist of
-- statement:
--   The Frm construction uses the frames Exist of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/NormalisedAdaptedVectorZero.lean#L282-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/NormalisedAdaptedVectorZero.lean#L282-L318

import Definitions.hex_11.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_NormalFrame0
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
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

theorem Formalism.IndefR.Seed.Frm.framesExist_of {T : Type} (Pg Sd : Finset (Pl D.host.E)) (Q : T → Finset (Pl D.host.E))
    (hT : ∀ PP ∈ Pg, ((D.sp.T : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal)
    (e ev : ∀ j : ℕ, ℕ → Fin (D.sp.Y j).rank → D.host.E) (z : ∀ j : ℕ, Fin (D.sp.Y j).rank → D.host.E)
    (κ : ℕ → ℕ → D.host.E) (s : ℕ → D.host.E)
    (haux : ∀ j, 1 ≤ j → j < D.R.m → IsHyperbolicFrameAt e ev z j) (hκ : ∀ j, 1 ≤ j → ∀ i, κ j i ≠ 0)
    (hs : ∀ j, 1 ≤ j → s j ≠ 0)
    (hu : ∀ PP ∈ Pg, ∀ j, 1 ≤ j → j < D.R.m → ∀ i < D.R.m - 1 - j, PP.valuation D.host.E (nfScal κ s j i) = 1)
    (hL : LatFramesExist Pg Sd Q e ev z κ s) : FramesExist D Pg Sd Q := by sorry
