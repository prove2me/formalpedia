-- Prove2me | Theorems.hex_38.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_StandardKernelAtTorus_adj_single
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.StandardKernelAtTorus.adj_single
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:09:50.415189+00:00
-- url     : https://prove2.me/theorems/3816ecc6-e769-5a64-8a3b-31a4bc0385a7
-- title:
--   Standard Kernel At Torus: adj single
-- statement:
--   The Standard Kernel At Torus construction uses the adj single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/StandardKernelAtTorus.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/StandardKernelAtTorus.lean#L22-L24

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardKernelAtTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.StandardKernelAtTorus
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
variable {E : Type} [Field E] [StarRing E] {a b : ℕ}

theorem GlobalTheory.IndefiniteRowSideFullHecke.StandardKernelAtTorus.adj_single (x : HomE E a b) (β : Fin b) (α : Fin a) :
    adj x (Pi.single β 1) α = star (x (Pi.single α 1) β) := by sorry
