-- Prove2me | Theorems.hex_47.hex_70.Thm_GlobalTheory_RowRep_hT_chg
-- name    : GlobalTheory.RowRep.hT_chg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:03:55.055081+00:00
-- url     : https://prove2.me/theorems/477012ec-5163-5d4a-9cb7-fdf890b910c5
-- title:
--   Row Rep: h T chg
-- statement:
--   The Row Rep construction uses the h T chg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowRepresentativesUpToFrameAdaptedIsometry.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowRepresentativesUpToFrameAdaptedIsometry.lean#L50-L56

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_68.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowRepresentativesUpToFrameAdaptedIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Act Formalism.L2.SG.Saturated
open GlobalTheory GlobalTheory.RowRep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {e f f' : Fin r → S.V}
  (hee : ∀ a b, S.hT (e a) (e b) = 0) (hff : ∀ a b, S.hT (f a) (f b) = 0)
  (hef : ∀ a b, S.hT (e a) (f b) = if a = b then 1 else 0)
  (hff' : ∀ a b, S.hT (f' a) (f' b) = 0)
  (hef' : ∀ a b, S.hT (e a) (f' b) = if a = b then 1 else 0)
  {σ : S.V ≃ₗ[E] S.V} (hσ : σ ∈ Formalism.HermitianLatticesTheory.isom S.hT)
  (hX' : ∀ x ∈ Submodule.span E (Set.range e), σ.symm x ∈ Submodule.span E (Set.range e))
include hee hff hef hff' hef' hσ hX'

theorem GlobalTheory.RowRep.hT_chg (v w : S.V) : S.hT (chg e f f' σ v) (chg e f f' σ w) = S.hT v w := by sorry
