-- Prove2me | Theorems.hex_46.hex_d5.Thm_GlobalTheory_Pass_LocDual_isSubFam_of_isSubSumOf
-- name    : GlobalTheory.Pass.LocDual.isSubFam_of_isSubSumOf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:44:21.488102+00:00
-- url     : https://prove2.me/theorems/46d592df-5dcd-5150-9e57-cf352578850a
-- title:
--   Loc Dual: is Sub Fam of is Sub Sum Of
-- statement:
--   The Loc Dual construction uses the is Sub Fam of is Sub Sum Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LiftAllSubSumsOfLiftFamilyMatrixFamily.lean#L15-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LiftAllSubSumsOfLiftFamilyMatrixFamily.lean#L15-L45

import Mathlib
import Definitions.hex_17.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSummandTw
import Definitions.hex_3c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftAllSubSumsOfLiftFamilyMatrixFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition GlobalTheory.Pass.LocDual
noncomputable section
open GlobalTheory GlobalTheory.Pass GlobalTheory.Pass.LocDual
variable {G : Type} [Group G] [TopologicalSpace G] {Qp : Type} [Field Qp]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]

theorem GlobalTheory.Pass.LocDual.isSubFam_of_isSubSumOf {ι : Type} {k : ℕ} (Ms : ι → (G →* Matrix (Fin k) (Fin k) LL))
    (W A A' : GRep G Qp LL O) (hW : BlochKatoDuality.IsSubSumOf W.ρ A.ρ A'.ρ) (hA : IsSubFam Ms A)
    (hA' : IsSubFam Ms A') : IsSubFam Ms W := by sorry
