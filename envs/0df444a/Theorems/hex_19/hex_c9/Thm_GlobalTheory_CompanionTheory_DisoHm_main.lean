-- Prove2me | Theorems.hex_19.hex_c9.Thm_GlobalTheory_CompanionTheory_DisoHm_main
-- name    : GlobalTheory.CompanionTheory.DisoHm.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:36:12.420222+00:00
-- url     : https://prove2.me/theorems/19c964ec-5af9-5b02-85b2-b529234b68de
-- title:
--   Diso Hm: main
-- statement:
--   The Diso Hm construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemBiInf.lean#L306-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemBiInf.lean#L306-L338

import Mathlib
import Definitions.hex_c1.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulMPull
import Definitions.hex_aa.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLiftTensorCompatStatement
import Definitions.hex_95.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBiInf
import Theorems.hex_b3.hex_fd.Thm_GlobalTheory_CompanionTheory_CoordRes_main
import Theorems.hex_5b.hex_3e.Thm_GlobalTheory_CompanionTheory_LocAic_main
import Theorems.hex_9d.hex_7b.Thm_GlobalTheory_CompanionTheory_SecRules_main
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Diso GlobalTheory.CompanionTheory.DisoHm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DisoHm

theorem GlobalTheory.CompanionTheory.DisoHm.main : ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] (h : OL l O) {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of O)) (U : Cov q) (s : ℕ) (hs : ∀ α, U.d α < s) (m : ℕ) (hG : ∀ T, TO q l s {⊤} T → Good (l := l) T m) (j : ℕ), DH.LocCmpq → DH.Zar2 → DH.PolyAll → KH.PolyTf → DH.ChartAlg → DH.ChartP → DH.ChartGood → DH.ChartGrConst → DH.IsFilS → KH.GlobBcSt → Function.Bijective ((gMor h (TO q l s {⊤}) m hG).pull j) := by sorry
