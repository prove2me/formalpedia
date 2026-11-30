-- Prove2me | Theorems.hex_03.hex_e9.Thm_P2M_Formalism_MainNotions_IntegralHeckeForms_baseChange_mono__27f9a63df87f
-- name    : P2M_Formalism_MainNotions_IntegralHeckeForms_baseChange_mono__27f9a63df87f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:33:53.890585+00:00
-- url     : https://prove2.me/theorems/03e9cbb2-5fd2-55d6-a0b3-08b844f2a49d
-- title:
--   P2 M Formalism Main Notions Integral Hecke Forms base Change mono  27f9a63df87f: P2 M Formalism Main Notions Integral Hecke Forms base Change mono  27f9a63df87f
-- statement:
--   The P2 M Formalism Main Notions Integral Hecke Forms base Change mono  27f9a63df87f construction uses the P2 M Formalism Main Notions Integral Hecke Forms base Change mono  27f9a63df87f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CommutingEndomorphismPreservesInvariants.lean#L1000-L1004
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CommutingEndomorphismPreservesInvariants.lean#L1000-L1004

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
open Formalism.IrreducibleCountingLemmas
variable {O : Type} [CommRing O] [IsDomain O] {W : Type} [AddCommGroup W] [Module O W]
  [Module (FractionRing O) W] [IsScalarTower O (FractionRing O) W]
omit [IsDomain O] [Module (FractionRing O) W] [IsScalarTower O (FractionRing O) W]

theorem P2M_Formalism_MainNotions_IntegralHeckeForms_baseChange_mono__27f9a63df87f (O' : Type) [CommRing O'] [Algebra O O'] {P V : Submodule O W} (h : P ≤ V) :
    P.baseChange O' ≤ V.baseChange O' := by sorry

alias «Formalism».«MainNotions».«IntegralHeckeForms».«baseChange_mono'» := P2M_Formalism_MainNotions_IntegralHeckeForms_baseChange_mono__27f9a63df87f
