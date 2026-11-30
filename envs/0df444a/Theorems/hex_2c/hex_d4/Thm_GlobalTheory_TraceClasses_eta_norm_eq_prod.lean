-- Prove2me | Theorems.hex_2c.hex_d4.Thm_GlobalTheory_TraceClasses_eta_norm_eq_prod
-- name    : GlobalTheory.TraceClasses.eta_norm_eq_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:11:02.910528+00:00
-- url     : https://prove2.me/theorems/2cd475e9-822d-5f35-9ff9-c37e4673a066
-- title:
--   Trace Classes: eta norm eq prod
-- statement:
--   The Trace Classes construction uses the eta norm eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsInfiniteDecomp.lean#L153-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsInfiniteDecomp.lean#L153-L179

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_QuadraticClassFieldTheory
import Definitions.hex_79.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EtaProdEqOfEverywhereNormDiv
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_5c.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscAA
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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

theorem GlobalTheory.TraceClasses.eta_norm_eq_prod {E L A ι : Type} [Field E] [Field L] [Algebra F E] [Algebra K L] [Field A]
    [Algebra F A] [Fintype ι] {B : ι → Type} [∀ i, Field (B i)]
    [∀ i, Algebra K (B i)] (ψ : ∀ i, A ⊗[F] K →+* B i) (h1 : ∀ i x, ψ i (1 ⊗ₜ x) = algebraMap K _ x)
    (hb : Function.Bijective fun y i => ψ i y) (hc : BaseChangeAt F E K L A)
    (hm : ∀ a b : Aˣ, eta F E A (a * b) = eta F E A a * eta F E A b) (x : (A ⊗[F] K)ˣ) :
    eta F E A (Units.map (Algebra.norm A : A ⊗[F] K →* A) x) =
      ∏ i, eta K L (B i) (Units.map (ψ i : A ⊗[F] K →* B i) x) := by sorry
