-- Prove2me | Theorems.hex_14.hex_17.Thm_GlobalTheory_CompanionTheory_ConeTopChart_rep_shift
-- name    : GlobalTheory.CompanionTheory.ConeTopChart.rep_shift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:58:22.812596+00:00
-- url     : https://prove2.me/theorems/14178c02-48f6-5b45-9704-fc477adaf926
-- title:
--   Cone Top Chart: rep shift
-- statement:
--   The Cone Top Chart construction uses the rep shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUniqueTopGradedRep.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUniqueTopGradedRep.lean#L21-L31

import Mathlib
import Definitions.hex_d9.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ZeroC
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_bd.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLocalFrameOfCoords
import Definitions.hex_4e.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedClassRepresentative
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Definitions.hex_2a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueTopGradedRep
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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeTopChart
open GlobalTheory.CompanionTheory.CupRep GlobalTheory.CompanionTheory.CocProd
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}

theorem GlobalTheory.CompanionTheory.ConeTopChart.rep_shift {a b : IdF A} {j : ℕ} {z z' : ∀ s : ComposableArrows C (j + 1), A.obj (s.obj (Fin.last (j + 1)))}
    {c : CH.H (sq a b) (j + 1)} (h : CrystallineSemistableComparison.Pb.Rep a b z c) (G : CH.Cn (CH.modF A) j)
    (hG : ∀ s : ComposableArrows C j, (show A.obj (s.obj (Fin.last j)) from G s) ∈ a.S _)
    (e : ∀ s : ComposableArrows C (j + 1), z' s - (z s + (show A.obj (s.obj (Fin.last (j + 1))) from CH.d _ j G s)) ∈ b.S _) :
    CrystallineSemistableComparison.Pb.Rep a b z' c := by sorry
