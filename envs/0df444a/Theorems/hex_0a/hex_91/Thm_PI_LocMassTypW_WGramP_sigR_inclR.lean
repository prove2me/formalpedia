-- Prove2me | Theorems.hex_0a.hex_91.Thm_PI_LocMassTypW_WGramP_sigR_inclR
-- name    : PI.LocMassTypW.WGramP.sigR_inclR
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:44:23.796523+00:00
-- url     : https://prove2.me/theorems/0a91562a-b6bd-59a6-957d-0598ca59f102
-- title:
--   WGram P: sig R incl R
-- statement:
--   The WGram P construction uses the sig R incl R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/HermitianFormStandardFrameVanishes.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/HermitianFormStandardFrameVanishes.lean#L72-L74

import Definitions.hex_57.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WField
import Definitions.hex_a1.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_HermitianFormStandardFrameVanishes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW PI.LocMassTypW.WGramP
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)

theorem PI.LocMassTypW.WGramP.sigR_inclR (v : HeightOneSpectrum (𝓞 F)) (e : E) :
    sigR (Fv F v) σ (inclR (Fv F v) e) = inclR (Fv F v) (σ e) := by sorry
