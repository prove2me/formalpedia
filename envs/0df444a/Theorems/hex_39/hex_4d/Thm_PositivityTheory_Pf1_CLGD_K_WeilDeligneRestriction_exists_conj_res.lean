-- Prove2me | Theorems.hex_39.hex_4d.Thm_PositivityTheory_Pf1_CLGD_K_WeilDeligneRestriction_exists_conj_res
-- name    : PositivityTheory.Pf1.CLGD.K.WeilDeligneRestriction.exists_conj_res
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:16:29.554797+00:00
-- url     : https://prove2.me/theorems/394d9042-a000-513b-90fc-1f4ac6c9c7e8
-- title:
--   Weil Deligne Restriction: exists conj res
-- statement:
--   The Weil Deligne Restriction construction uses the exists conj res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/WeilDeligneRestriction.lean#L87-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/WeilDeligneRestriction.lean#L87-L129

import Mathlib
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_07.hex_72.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_WeilDeligneRestriction
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory.WeilDeligne PositivityTheory.Pf1.CLGD.DescRes
open scoped Pointwise
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
open PositivityTheory.Pf1.CLGD.K.WeilDeligneRestriction
variable {E E' Ω : Type} [Field E] [NumberField E] [Field E'] [NumberField E'] [Field Ω]
  [Algebra E E'] [Algebra E Ω] [Algebra E' Ω] [IsScalarTower E E' Ω] [IsAlgClosure E Ω] [IsAlgClosure E' Ω]
  {A : ValuationSubring Ω}
variable {w : HeightOneSpectrum (𝓞 E)} {w' : HeightOneSpectrum (𝓞 E')}
  (h : IsPlaceOver A w) (h' : IsPlaceOver A w')
  {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]

theorem PositivityTheory.Pf1.CLGD.K.WeilDeligneRestriction.exists_conj_res (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) (hl' : ((l : ℕ) : 𝓞 E') ∉ w'.asIdeal)
    {t : Ine (F := E) A →* Multiplicative ℤ_[l]} {t' : Ine (F := E') A →* Multiplicative ℤ_[l]}
    (ht : IsTameChar t) (ht' : IsTameChar t') {r : G E Ω →* GL n (Qbar l)} {N : Matrix n n (Qbar l)}
    (hN : IsMonodromy t r N) {φ : Weil h} (hφ : deg φ = 1) {φ' : Weil h'} (hφ' : deg φ' = 1) {c' : Qbar l}
    (hct : ∀ σ, tval t (resIne E A σ) = c' * tval t' σ) :
    ∃ b : Qbar l, ∀ g, exp (b • N) * wdMat t hφ r N (resW h h' g) =
      wdMat t' hφ' (r.comp (resG E (E' := E') (Ω := Ω))) (c' • N) g * exp (b • N) := by sorry
