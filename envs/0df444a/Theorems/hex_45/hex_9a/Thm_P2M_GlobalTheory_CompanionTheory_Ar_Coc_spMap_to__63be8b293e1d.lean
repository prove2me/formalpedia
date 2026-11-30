-- Prove2me | Theorems.hex_45.hex_9a.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Coc_spMap_to__63be8b293e1d
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Coc_spMap_to__63be8b293e1d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:05:36.947282+00:00
-- url     : https://prove2.me/theorems/459a0563-3ff4-5d24-b4d7-4f87d71692dd
-- title:
--   P2 M Global Theory Companion Theory Ar Coc sp Map to  63be8b293e1d: P2 M Global Theory Companion Theory Ar Coc sp Map to  63be8b293e1d
-- statement:
--   The P2 M Global Theory Companion Theory Ar Coc sp Map to  63be8b293e1d construction uses the P2 M Global Theory Companion Theory Ar Coc sp Map to  63be8b293e1d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TranslDiffEq.lean#L143-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TranslDiffEq.lean#L143-L145

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc

theorem P2M_GlobalTheory_CompanionTheory_Ar_Coc_spMap_to__63be8b293e1d {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (a : A) :
    ((spMap f).appTop).hom (toΓ A a) = toΓ B (f a) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Coc».«spMap_toΓ» := P2M_GlobalTheory_CompanionTheory_Ar_Coc_spMap_to__63be8b293e1d
