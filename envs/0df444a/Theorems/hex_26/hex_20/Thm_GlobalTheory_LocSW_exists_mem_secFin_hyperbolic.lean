-- Prove2me | Theorems.hex_26.hex_20.Thm_GlobalTheory_LocSW_exists_mem_secFin_hyperbolic
-- name    : GlobalTheory.LocSW.exists_mem_secFin_hyperbolic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:45:05.399379+00:00
-- url     : https://prove2.me/theorems/26200342-0995-51e3-a3cf-76edd5d4e6e8
-- title:
--   Loc SW: exists mem sec Fin hyperbolic
-- statement:
--   The Loc SW construction uses the exists mem sec Fin hyperbolic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsMemSecFinHyperbolic.lean#L67-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsMemSecFinHyperbolic.lean#L67-L81

import Mathlib
import Definitions.hex_27.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemKFinOfIsLocallyConstant
import Definitions.hex_4d.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsotropicComplGram
import Definitions.hex_d7.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCompactUnderWittChart
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_96.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantLinOm
import Definitions.hex_53.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EventuallyMemIntMatIff
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_78.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsStdMulShift
import Definitions.hex_72.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicAddCharNontrivialFinitePlace
import Definitions.hex_c9.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMemSecFinHyperbolic
import Theorems.hex_0f.hex_a4.Thm_GlobalTheory_GlEmbed_hQ
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.WeilM GlobalTheory.LocIntw
open GlobalTheory GlobalTheory.LocSW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n m : ℕ}
  {Q : Matrix (Fin (n + n)) (Fin (n + n)) E}
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem GlobalTheory.LocSW.exists_mem_secFin_hyperbolic (hc : IsCMExt F E σ) (hQ : Q = StdUnn.blk4 0 1 (-1) 0) {ψ : AddChar (AF F) ℂ}
    (hψ : IsCharAF F ψ) (v : HeightOneSpectrum (𝓞 F)) :
    ∃ f ∈ secFin σ hQ ψ 1 !![0, 1; 1, 0] v, f 1 ≠ 0 ∧
      f ∈ psUp _ σ Q (absEv F E v) (KUpFin σ Q v) (charAt 1 v) ((((2 : ℕ) : ℂ) - n) / 2) := by sorry
