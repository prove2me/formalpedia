-- Prove2me | Theorems.hex_1b.hex_bf.Thm_GlobalTheory_St_G_FirstFactorFrame_fst_of_sig
-- name    : GlobalTheory.St.G.FirstFactorFrame.fst_of_sig
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:16:52.596247+00:00
-- url     : https://prove2.me/theorems/1bbf3ea0-a60b-5b94-98fe-22d430b946fe
-- title:
--   First Factor Frame: fst of sig
-- statement:
--   The First Factor Frame construction uses the fst of sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SplitPlaceFirstFactorLocalFrame.lean#L58-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SplitPlaceFirstFactorLocalFrame.lean#L58-L64

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_f9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceLatticeComponentsStatement
import Definitions.hex_9e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicPropertiesStatement
import Definitions.hex_9e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstComponentsBasisLocalLatticeSplitStatement
import Definitions.hex_6a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLocalLevelUnitriangularIffStatement
import Definitions.hex_35.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceFirstFactorLocalFrame
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.FirstFactorFrame
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)} (σ : E →ₐ[F] E)
  (sp : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F)

theorem GlobalTheory.St.G.FirstFactorFrame.fst_of_sig (hsig : ∀ x, sp (sigR σ (v.adicCompletion F) x) = swapR _ (sp x)) {n : ℕ}
    (e : E ⊗[F] v.adicCompletion F) (he : sp e = (1, 0)) (x : Fin n → E ⊗[F] v.adicCompletion F)
    (hx : x = sigR σ (v.adicCompletion F) e • x) (a : Fin n) : (sp (x a)).1 = 0 := by sorry
