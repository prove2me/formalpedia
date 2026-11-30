-- Prove2me | Theorems.hex_3a.hex_ee.Thm_GlobalTheory_TraceClasses_exists_global
-- name    : GlobalTheory.TraceClasses.exists_global
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:11:03.987222+00:00
-- url     : https://prove2.me/theorems/3aeebc39-e454-599f-b89d-e20f30990564
-- title:
--   Trace Classes: exists global
-- statement:
--   The Trace Classes construction uses the exists global property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsInfiniteDecomp.lean#L276-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsInfiniteDecomp.lean#L276-L345

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_QuadraticClassFieldTheory
import Definitions.hex_79.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EtaProdEqOfEverywhereNormDiv
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_5c.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscAA
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.QuadSymbol
open scoped TensorProduct
open GlobalTheory GlobalTheory.TraceClasses
variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
variable {F K}
variable {L : Type} [Field L] [NumberField L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
  (e : Module.Basis (Fin 2) K L) (h0 : e 0 = 1) {d : K} (h1 : e 1 * e 1 = algebraMap K L d)
include h0 h1

theorem GlobalTheory.TraceClasses.exists_global {E : Type} [Field E] [NumberField E] [Algebra F E] [Algebra E L] [Algebra F L]
    [IsScalarTower F K L] [IsScalarTower F E L] [Algebra.IsQuadraticExtension F E]
    (hadj : Algebra.adjoin K (Set.range (algebraMap E L)) = ⊤)
    (x : ∀ v : HeightOneSpectrum (𝓞 F), (v.adicCompletion F ⊗[F] K)ˣ)
    (y : ∀ v : InfinitePlace F, (v.Completion ⊗[F] K)ˣ)
    (hx : {v | ¬ IsValue (1 ⊗ₜ d) (x v : v.adicCompletion F ⊗[F] K)}.Finite) (δ : Fˣ)
    (hf : ∀ v, Units.map (Algebra.norm (v.adicCompletion F) : _ →* _) (x v) / QuadSymbol.toUnits F _ δ ∈
      normGroup F E (v.adicCompletion F))
    (hi : ∀ v, Units.map (Algebra.norm v.Completion : _ →* _) (y v) / QuadSymbol.toUnits F _ δ ∈
      normGroup F E v.Completion) :
    ∃ t : Kˣ, (∀ v, IsValue (1 ⊗ₜ d) ((x v : v.adicCompletion F ⊗[F] K) * (1 ⊗ₜ (t⁻¹ : K)))) ∧
      ∀ v, IsValue (1 ⊗ₜ d) ((y v : v.Completion ⊗[F] K) * (1 ⊗ₜ (t⁻¹ : K))) := by sorry
