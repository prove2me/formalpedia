-- Prove2me | Theorems.hex_18.hex_fc.Thm_PositivityTheory_Sph_unrAt_one
-- name    : PositivityTheory.Sph.unrAt_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:08:29.084354+00:00
-- url     : https://prove2.me/theorems/18fc7e83-970d-5511-b344-223886a08bca
-- title:
--   Sph: unr At one
-- statement:
--   The Sph construction uses the unr At one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunChar.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunChar.lean#L10-L12

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_0f.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharactersAgreeInertUnramified
import Definitions.hex_8d.hex_dc.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes

theorem PositivityTheory.Sph.unrAt_one {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : HeightOneSpectrum (𝓞 E)) : UnrAt (1 : Chr F E) w := by sorry
