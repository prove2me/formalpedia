-- Prove2me | Theorems.hex_0f.hex_ed.Thm_PositivityTheory_Pf1_CLGD_K_SplitPlaceExtension_exists_isPlaceOver
-- name    : PositivityTheory.Pf1.CLGD.K.SplitPlaceExtension.exists_isPlaceOver
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:15:20.06317+00:00
-- url     : https://prove2.me/theorems/0fed064f-5d1d-5b72-910c-489181008ed9
-- title:
--   Split Place Extension: exists is Place Over
-- statement:
--   The Split Place Extension construction uses the exists is Place Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/SplitPlaceExtension.lean#L26-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/SplitPlaceExtension.lean#L26-L39

import Mathlib
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_69.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_SplitPlaceExtension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a3.hex_17.Thm_ReciprocityTheory_Gal_exists_isPlaceOver

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K PositivityTheory.Pf1.CLGD.K.SplitPlaceExtension
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]

theorem PositivityTheory.Pf1.CLGD.K.SplitPlaceExtension.exists_isPlaceOver (A : ValuationSubring Ω) (x₀ : 𝓞 K) (hx₀ : x₀ ≠ 0)
    (hv : A.valuation (algebraMap K Ω (x₀ : K)) < 1) : ∃ v : HeightOneSpectrum (𝓞 K), IsPlaceOver A v := by sorry
