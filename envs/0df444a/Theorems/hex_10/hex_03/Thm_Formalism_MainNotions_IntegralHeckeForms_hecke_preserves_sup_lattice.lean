-- Prove2me | Theorems.hex_10.hex_03.Thm_Formalism_MainNotions_IntegralHeckeForms_hecke_preserves_sup_lattice
-- name    : Formalism.MainNotions.IntegralHeckeForms.hecke_preserves_sup_lattice
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:39:49.530525+00:00
-- url     : https://prove2.me/theorems/1003b375-7b6d-4948-8d2c-239c16ea5e8e
-- title:
--   Integral Hecke Forms: hecke preserves sup lattice
-- statement:
--   The Integral Hecke Forms construction uses the hecke preserves sup lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CommutingEndomorphismPreservesInvariants.lean#L1302-L1308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CommutingEndomorphismPreservesInvariants.lean#L1302-L1308

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_5f.hex_d2.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCutOperator
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_c0.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWExportTransfer
import Definitions.hex_e7.hex_f3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWLengthBaseChange
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)

theorem Formalism.MainNotions.IntegralHeckeForms.hecke_preserves_sup_lattice (D : Formalism.BasicNotions.D7) (hB : Formalism.MainNotions.ExistsIdealDenominator.IntegralitySecondClauseSupLattice D) (hC : HeckeCommutation D) (i : D.ntw.Tw) (hi : D.ntw.NonzeroIndexPlace i) (j : ℕ)
    (hj : j ∈ Finset.Icc 1 D.R.m) (b : Bool) (k : ℕ) (P : PlE D.host) (h : HkIdx i k P) :
    (Mall D.nexp i j b).map (hkO D.nexp i j b k P) ≤ Mall D.nexp i j b := by sorry
