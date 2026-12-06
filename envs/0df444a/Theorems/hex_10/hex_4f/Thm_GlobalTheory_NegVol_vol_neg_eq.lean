-- Prove2me | Theorems.hex_10.hex_4f.Thm_GlobalTheory_NegVol_vol_neg_eq
-- name    : GlobalTheory.NegVol.vol_neg_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:35:39.627395+00:00
-- url     : https://prove2.me/theorems/104f2126-6dca-5fe0-af68-a4ea9941490d
-- title:
--   Neg Vol: vol neg eq
-- statement:
--   The Neg Vol construction uses the vol neg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/VolumeNegativeDefiniteEqOpposite.lean#L55-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/VolumeNegativeDefiniteEqOpposite.lean#L55-L104

import Mathlib
import Definitions.hex_96.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NegGram
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryGroupNegFormCompatibleStatement
import Definitions.hex_77.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NegDefiniteSelfDualStabilizerVolumeOneStatement
import Definitions.hex_b4.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianSpaceOppositeFormSignatureConditionStatement
import Definitions.hex_cf.hex_82.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeStabilizerDoubleCosetsClassRestMassStatement
import Definitions.hex_81.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolumeNegativeDefiniteEqOpposite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.NegVol

theorem GlobalTheory.NegVol.vol_neg_eq : ∀ D : D7, VolTie D → ∀ (W : HSpace D.host.E) (n : ℕ), W.SigOK → (∀ τ, W.sig τ = (0, n)) →
    D.vol W = D.vol (GlobalTheory.NegSpace.neg W) := by sorry
