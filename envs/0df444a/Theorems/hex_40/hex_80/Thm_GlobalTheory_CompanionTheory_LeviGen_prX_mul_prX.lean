-- Prove2me | Theorems.hex_40.hex_80.Thm_GlobalTheory_CompanionTheory_LeviGen_prX_mul_prX
-- name    : GlobalTheory.CompanionTheory.LeviGen.prX_mul_prX
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:20:34.708505+00:00
-- url     : https://prove2.me/theorems/40801913-4fe5-526e-a188-b28be1cab0dd
-- title:
--   Levi Gen: pr X mul pr X
-- statement:
--   The Levi Gen construction uses the pr X mul pr X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L63-L66

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open Formalism.UG (cT)
noncomputable section
open Matrix
open Formalism.UG (cT)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviGen
variable {A : Type} [CommRing A] {s : A →+* A} {n r : ℕ} {J : Matrix (Fin n) (Fin n) A}
  {X Y : Matrix (Fin n) (Fin r) A}
variable (hxx : cT s X * J * X = 0) (hyy : cT s Y * J * Y = 0) (hxy : cT s X * J * Y = 1)
  (hyx : cT s Y * J * X = 1)
include hyx

theorem GlobalTheory.CompanionTheory.LeviGen.prX_mul_prX (d e : Fin r → A) : prX s J X Y d * prX s J X Y e = prX s J X Y (d * e) := by sorry
