-- Prove2me | Theorems.hex_2b.hex_9c.Thm_GlobalTheory_SplitOnto_adj_one
-- name    : GlobalTheory.SplitOnto.adj_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:01:20.267749+00:00
-- url     : https://prove2.me/theorems/2b9ce1a0-7456-5a3c-bdf2-b339e25d8eea
-- title:
--   Split Onto: adj one
-- statement:
--   The Split Onto construction uses the adj one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsSplitSupportedUnitaryComponent.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsSplitSupportedUnitaryComponent.lean#L26-L27

import Mathlib
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_62.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.SplitHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitOnto
variable {A : Type} [CommRing A] {n : ℕ}
variable {c : A →+* A} {G H : Matrix (Fin n) (Fin n) A}

theorem GlobalTheory.SplitOnto.adj_one (h : G * H = 1) : adj c G H 1 = 1 := by sorry
