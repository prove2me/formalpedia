-- Prove2me | Theorems.hex_43.hex_55.Thm_GlobalTheory_SplitRead_exists_reading_laws
-- name    : GlobalTheory.SplitRead.exists_reading_laws
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:02:09.583578+00:00
-- url     : https://prove2.me/theorems/43556f34-5b81-57b4-ae95-7064777d131f
-- title:
--   Split Read: exists reading laws
-- statement:
--   The Split Read construction uses the exists reading laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ExistsReadingLaws.lean#L177-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ExistsReadingLaws.lean#L177-L191

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_19.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsParahoricVec
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsReadingLaws
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitRead
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne GlobalTheory.ThetaExh GlobalTheory.RowTie GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
variable {T : WDTie N A} (S : Reading T)

theorem GlobalTheory.SplitRead.exists_reading_laws (T : WDTie N A)
    (rc : ∀ (w : PlE H) n, Irr (w.adicCompletion H.E) n →
      WD (E := H.E) (A := N.plOm.1 w) (w := w) (N.plOm.2 w))
    (hrc : ∀ w, IsSplitPl H w → RecLaws (rc w))
    (hs : ∀ w, IsSplitPl H w → ∀ n a, WD.lpDim a = n → ∃ π, rc w n π = a)
    (hW : ∀ i w, IsSplitPl H w → ∀ σ, what₂.isot (N.j i) σ ≠ ⊥ → A.lpDim (A.locW i σ w) = R.r)
    (hV : ∀ i w, IsSplitPl H w → ∀ P, A.lpDim (A.locV i P w) = R.r + R.t)
    (hmu : ∀ i w, IsSplitPl H w → ∃ (χ : _) (h : IsSmoothChar χ), IsUnitaryChar χ ∧
      rc w 1 (Irr.ofDet 1 χ h) = T.e w (A.locG (A.muC i) w))
    (heta : ∀ w, IsSplitPl H w → ∃ (χ : _) (h : IsSmoothChar χ),
      rc w 1 (Irr.ofDet 1 χ h) = T.e w (A.locG A.etaTinv w)) :
    ∃ S : Reading T, Laws S ∧ ∀ i w hw, (S i w hw).rc = rc w := by sorry
