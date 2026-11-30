-- Prove2me | Theorems.hex_32.hex_38.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_Step2E_passage_to_quotient
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2E.passage_to_quotient
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:14:35.283932+00:00
-- url     : https://prove2.me/theorems/32381913-aa64-51ed-b133-63ee19f400c1
-- title:
--   Step2 E: passage to quotient
-- statement:
--   The Step2 E construction uses the passage to quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FiltrationQuotientFiniteDimensional.lean#L134-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FiltrationQuotientFiniteDimensional.lean#L134-L296

import Definitions.hex_65.hex_b2.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemZeroSubCoe
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_c2.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationQuotientFiniteDimensional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2E
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.N.Pv.LocalLengthBound TensorProduct
open Formalism.MainNotions.CrystallineLiftingInputs (DL)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n)

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2E.passage_to_quotient [NeZero n] (hK : Sh.LemK W) (hD : Sh.FilDim W) (hR : Sh.ExpRing W)
    (hE : Sh.ExpRules W) {d : ℕ} {T₁ T₂ : LocLat G Qp LL O} {F : LatHom T₁.L T₂.L}
    {b : ZMod n → ℕ} {S η m : ℕ} (hDq : DdREqDcris PD LL) (hS : SetCS W d T₁ T₂ F b S η m)
    [IsDomain O] [IsPrincipalIdealRing O] [IsFractionRing O LL]
    {FF : Type} [AddCommGroup FF] [Module O FF] [Module.Finite O FF] (F₁ : Submodule O FF)
    (uh : ZMod n → ↥F₁ →ₗ[O] W.DD T₂)
    (hq : ∀ c ∈ evens n d, ∀ f, Formalism.MainNotions.LiftingTheory.qp W ^ η • uh c f ∈ W.N T₂)
    (hdl : ∀ c ∈ evens n d, ∀ f, DL W T₂ (c + 1) (uh c f))
    (hg : ∀ c ∈ evens n d, ∀ f, W.γ T₂ (uh c f) - uh c f ∈ W.N T₂) (lenO : ℕ∞) (cc : ℝ) :
    ∃ F₂ : Submodule O FF, F₂ ≤ F₁ ∧ PChain lenO m cc F₁ F₂ (evens n d).card 0 ∧
      (m = 0 → F₂ = F₁) ∧ ∀ c ∈ evens n d, ∀ f : ↥F₁, (f : FF) ∈ F₂ → uh c f ∈ W.N T₂ := by sorry
