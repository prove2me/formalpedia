-- Prove2me | Theorems.hex_48.hex_a7.Thm_Formalism_MainNotions_BridgeLemma_psi_Uw
-- name    : Formalism.MainNotions.BridgeLemma.psi_Uw
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:12:05.188787+00:00
-- url     : https://prove2.me/theorems/48a79023-5909-5226-8020-e9b873b81491
-- title:
--   Bridge Lemma: psi Uw
-- statement:
--   The Bridge Lemma construction uses the psi Uw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L46-L52

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} (A : ∀ p : HeightOneSpectrum (𝓞 F), LocAt F E sig p) (δ : ∀ p, (A p).Fp)
variable {A δ}
variable (H : DiffHyp A δ)
include H

theorem Formalism.MainNotions.BridgeLemma.psi_Uw (p : HeightOneSpectrum (𝓞 F)) (w u : (A p).Ep) (hu : u ∈ Uw A δ p w) : (A p).psiE (w * u) = 1 := by sorry
