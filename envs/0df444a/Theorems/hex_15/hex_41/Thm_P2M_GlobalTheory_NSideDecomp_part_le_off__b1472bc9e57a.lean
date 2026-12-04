-- Prove2me | Theorems.hex_15.hex_41.Thm_P2M_GlobalTheory_NSideDecomp_part_le_off__b1472bc9e57a
-- name    : P2M_GlobalTheory_NSideDecomp_part_le_off__b1472bc9e57a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:14.695578+00:00
-- url     : https://prove2.me/theorems/1541e662-abd1-5408-b529-2222d720e4e0
-- title:
--   P2 M Global Theory NSide Decomp part le off  b1472bc9e57a: P2 M Global Theory NSide Decomp part le off  b1472bc9e57a
-- statement:
--   The P2 M Global Theory NSide Decomp part le off  b1472bc9e57a construction uses the P2 M Global Theory NSide Decomp part le off  b1472bc9e57a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RationalFormEqSumLocalisationProjections.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RationalFormEqSumLocalisationProjections.lean#L10-L14

import Mathlib
import Definitions.hex_31.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RowsExhaust
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Definitions.hex_17.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalFormEqSumLocalisationProjections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef NumberField IsDedekindDomain GlobalTheory.EtaJoin
noncomputable section
open GlobalTheory GlobalTheory.NSideDecomp

theorem P2M_GlobalTheory_NSideDecomp_part_le_off__b1472bc9e57a {O K V : Type} [CommRing O] [Field K] [Algebra O K] [AddCommGroup V] [Module K V]
    [Module O V] [IsScalarTower O K V] [IsLocalRing O] (T : Subalgebra O (Module.End K V)) {I J : Ideal T}
    (h : I ≠ J) : NCov.part T I ≤ NCov.off T J := by sorry

alias «GlobalTheory».«NSideDecomp».«part_le_off'» := P2M_GlobalTheory_NSideDecomp_part_le_off__b1472bc9e57a
