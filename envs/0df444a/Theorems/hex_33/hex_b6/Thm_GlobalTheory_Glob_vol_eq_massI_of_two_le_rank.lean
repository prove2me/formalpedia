-- Prove2me | Theorems.hex_33.hex_b6.Thm_GlobalTheory_Glob_vol_eq_massI_of_two_le_rank
-- name    : GlobalTheory.Glob.vol_eq_massI_of_two_le_rank
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T18:57:14.902378+00:00
-- url     : https://prove2.me/theorems/33b655e4-bc98-5407-ab6d-486913228ff4
-- title:
--   Glob: vol eq mass I of two le rank
-- statement:
--   The Glob construction uses the vol eq mass I of two le rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/VolEqMassSelfDualRankGeTwo.lean#L27-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/VolEqMassSelfDualRankGeTwo.lean#L27-L43

import Mathlib
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_e5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsHermitianSpaceSelfDualLatticeSignatureStatement
import Definitions.hex_e0.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolumeRatioUpPositiveLineStatement
import Definitions.hex_f5.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolEqMassSelfDualRankGeTwo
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
open GlobalTheory GlobalTheory.Glob

theorem GlobalTheory.Glob.vol_eq_massI_of_two_le_rank : ∀ D : D7, VolTie D → Conclusion2 D → DefiniteVolumeEqMass D → ∀ (W : HSpace D.host.E) (P Q : ℕ),
    W.SigOK → (∀ τ, W.sig τ = (P, Q)) → 2 ≤ P + Q → D.vol W = massI D (P + Q) := by sorry
