-- Prove2me | Theorems.hex_3d.hex_5a.Thm_GlobalTheory_CompanionTheory_ContAcr_simple_all
-- name    : GlobalTheory.CompanionTheory.ContAcr.simple_all
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:55:39.924809+00:00
-- url     : https://prove2.me/theorems/3d5ab780-8f41-5c41-beaa-0491c119108b
-- title:
--   Cont Acr: simple all
-- statement:
--   The Cont Acr construction uses the simple all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousFunctionsPeriodRingSeparation.lean#L182-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousFunctionsPeriodRingSeparation.lean#L182-L219

import Mathlib
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_7f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFunctionsPeriodRingSeparation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContAcr
open TopologicalSpace
variable {l : ℕ} [Fact l.Prime]
variable {A D : PAlg l} {Γ : Type} [TopologicalSpace Γ]

theorem GlobalTheory.CompanionTheory.ContAcr.simple_all (j : A ⟶ D) (e : Γ → (D ⟶ A)) (ind : Clopens Γ → D.A)
    (hmul : ∀ V W, ind (V ⊓ W) = ind V * ind W)
    (hloc : ∀ (h : D.A) z, ∃ V : Clopens Γ, z ∈ V ∧ ind V * (h - Hom.f j (Hom.f (e z) h)) ∈ Ideal.span {D.pi})
    (n : ℕ) (x : D.Acr n) : Simple (mapAcr j n) (fun z => mapAcr (e z) n) (EE ind n) x := by sorry
