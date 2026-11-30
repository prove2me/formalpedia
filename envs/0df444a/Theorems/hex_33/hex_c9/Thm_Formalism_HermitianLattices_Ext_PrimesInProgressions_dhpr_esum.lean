-- Prove2me | Theorems.hex_33.hex_c9.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_dhpr_esum
-- name    : Formalism.HermitianLattices.Ext.PrimesInProgressions.dhpr_esum
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:55:28.323356+00:00
-- url     : https://prove2.me/theorems/33c95a81-b6fc-486b-a57a-d1e0085f2d3a
-- title:
--   Primes In Progressions: dhpr esum
-- statement:
--   The Primes In Progressions construction uses the dhpr esum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/GenusMeanAsymptotics/JacobiCharacterSums/PNTDHPrimeB.lean#L163-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/GenusMeanAsymptotics/JacobiCharacterSums/PNTDHPrimeB.lean#L163-L206

import Mathlib
import Definitions.hex_9e.hex_33.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTDHPrimeB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.PrimesInProgressions

theorem Formalism.HermitianLattices.Ext.PrimesInProgressions.dhpr_esum (v0 V : ℕ) :
    ∑ v ∈ Ico v0 V, ((v : ℝ) + 1) * Real.exp (-((v : ℝ) / 2)) ≤
      20 * Real.exp (-((v0 : ℝ) / 4)) := by sorry
