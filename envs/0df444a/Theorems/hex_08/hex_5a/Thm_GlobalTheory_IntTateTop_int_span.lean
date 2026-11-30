-- Prove2me | Theorems.hex_08.hex_5a.Thm_GlobalTheory_IntTateTop_int_span
-- name    : GlobalTheory.IntTateTop.int_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:13:38.206134+00:00
-- url     : https://prove2.me/theorems/085a9b74-b8ec-5fd4-98b3-c3e79c6b6a31
-- title:
--   Int Tate Top: int span
-- statement:
--   The Int Tate Top construction uses the int span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralTateH2Top.lean#L21-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralTateH2Top.lean#L21-L105

import Mathlib
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_26.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntTwoCocycleEqPowSmulOfReductionCoboundary
import Definitions.hex_09.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicCoboundaryOfDivisible
import Definitions.hex_e6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousTwoCocycleMultipleOfFundamental
import Definitions.hex_5f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFundamentalTwoCocycleOfLocalTateDualityStatement
import Definitions.hex_3f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralTateH2Top
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
noncomputable section
open GlobalTheory GlobalTheory.IntTateTop
open GlobalTheory.TateTop GlobalTheory.PadicH2Separated
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G]

theorem GlobalTheory.IntTateTop.int_span [IsTopologicalGroup G] [CompactSpace G] (χ : G →* ℤ_[l]ˣ) (c : G × G → ℤ_[l])
    (hχ : Continuous (fun g => (χ g : ℤ_[l]))) (hgen : ∀ r, Gen χ r c)
    (hfin : ∀ r : ℕ, 0 < r → Finite (ReciprocityTheory.Gal.H1 (ReciprocityTheory.Gal.charRep
      ((Units.map (PadicInt.toZModPow r : ℤ_[l] →+* ZMod (l ^ r)).toMonoidHom).comp χ))))
    (w : G × G → ℤ_[l]) (hwc : Continuous w)
    (hwcoc : ∀ g h k, (χ g : ℤ_[l]) * w (h, k) - w (g * h, k) + w (g, h * k) - w (g, h) = 0) :
    ∃ (x : ℤ_[l]) (f : G → ℤ_[l]), Continuous f ∧
      ∀ g h, (χ g : ℤ_[l]) * f h - f (g * h) + f g = w (g, h) - x * c (g, h) := by sorry
