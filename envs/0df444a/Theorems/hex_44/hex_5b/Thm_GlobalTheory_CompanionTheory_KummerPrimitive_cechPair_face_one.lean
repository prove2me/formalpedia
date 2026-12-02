-- Prove2me | Theorems.hex_44.hex_5b.Thm_GlobalTheory_CompanionTheory_KummerPrimitive_cechPair_face_one
-- name    : GlobalTheory.CompanionTheory.KummerPrimitive.cechPair_face_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:27:20.166076+00:00
-- url     : https://prove2.me/theorems/445b3865-0bd9-5e87-85b5-b66049eb1769
-- title:
--   Kummer Primitive: cech Pair face one
-- statement:
--   The Kummer Primitive construction uses the cech Pair face one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechTripleSubfaceZero.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechTripleSubfaceZero.lean#L64-L66

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_86.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechTripleSubfaceZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KummerPrimitive
variable (hC : CechPt) {Y X : Scheme.{0}} (f : Y ⟶ X) {V V' : Scheme.{0}}
include hC

theorem GlobalTheory.CompanionTheory.KummerPrimitive.cechPair_face_one (b c : V ⟶ Y) (h : b ≫ f = c ≫ f) : (pt1 f b c h).face 1 = pt0 f b := by sorry
