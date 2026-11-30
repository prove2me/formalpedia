-- Prove2me | Theorems.hex_3d.hex_86.Thm_GlobalTheory_GenSpan_gen_zmod
-- name    : GlobalTheory.GenSpan.gen_zmod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T05:36:18.459581+00:00
-- url     : https://prove2.me/theorems/3d8650b5-294f-5fc8-9242-ffa025a4f010
-- title:
--   Gen Span: gen zmod
-- statement:
--   The Gen Span construction uses the gen zmod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousTwoCocycleMultipleOfFundamental.lean#L20-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousTwoCocycleMultipleOfFundamental.lean#L20-L46

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_26.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntTwoCocycleEqPowSmulOfReductionCoboundary
import Definitions.hex_09.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicCoboundaryOfDivisible
import Definitions.hex_e6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousTwoCocycleMultipleOfFundamental
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.GenSpan
open GlobalTheory.TateTop ReciprocityTheory.Gal
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G]

theorem GlobalTheory.GenSpan.gen_zmod {χ : G →* ℤ_[l]ˣ} {r : ℕ} {c : G × G → ℤ_[l]} (h : Gen χ r c) :
    (IsLocallyConstant (fun p => PadicInt.toZModPow r (c p)) ∧
      ∀ g k m, PadicInt.toZModPow r (χ g : ℤ_[l]) * PadicInt.toZModPow r (c (k, m))
        - PadicInt.toZModPow r (c (g * k, m)) + PadicInt.toZModPow r (c (g, k * m))
        - PadicInt.toZModPow r (c (g, k)) = 0) ∧
    (∀ z : G × G → ZMod (l ^ r), IsLocallyConstant z →
      (∀ g k m, PadicInt.toZModPow r (χ g : ℤ_[l]) * z (k, m) - z (g * k, m) + z (g, k * m)
        - z (g, k) = 0) →
      ∃ (x : ZMod (l ^ r)) (b : G → ZMod (l ^ r)), IsLocallyConstant b ∧ ∀ p,
        z p = PadicInt.toZModPow r (c p) * x +
          (PadicInt.toZModPow r (χ p.1 : ℤ_[l]) * b p.2 - b (p.1 * p.2) + b p.1)) ∧
    (∀ (x : ZMod (l ^ r)) (b : G → ZMod (l ^ r)), IsLocallyConstant b →
      (∀ p, PadicInt.toZModPow r (c p) * x =
          PadicInt.toZModPow r (χ p.1 : ℤ_[l]) * b p.2 - b (p.1 * p.2) + b p.1) → x = 0) := by sorry
