-- Prove2me | Theorems.hex_42.hex_a0.Thm_GlobalTheory_AbLaw_SecOn_isBaseChange_restrict
-- name    : GlobalTheory.AbLaw.SecOn.isBaseChange_restrict
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:07:02.891779+00:00
-- url     : https://prove2.me/theorems/42a0646d-d93d-5af9-9ec8-8bb696172d9d
-- title:
--   Sec On: is Base Change restrict
-- statement:
--   The Sec On construction uses the is Base Change restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/IsLocalizedModuleResBasicOpenOfQcqs.lean#L63-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/IsLocalizedModuleResBasicOpenOfQcqs.lean#L63-L70

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulEqMapOfIsCompactOfIsQuasiSeparated
import Definitions.hex_5f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_BijectiveToPushforwardComp
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.AbLaw
variable {X X' : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
open GlobalTheory.AbLaw.SecOn
open GlobalTheory.LB
variable {M : LB X} {V W : X.Opens}

theorem GlobalTheory.AbLaw.SecOn.isBaseChange_restrict (hM : M.IsLB) (hV : IsAffineOpen V) (hW : IsAffineOpen W) (h : W ≤ V)
    [Algebra Γ(X, V) Γ(X, W)] [Module Γ(X, V) (SecOn M W)]
    [IsScalarTower Γ(X, V) Γ(X, W) (SecOn M W)]
    (halg : ∀ r, algebraMap Γ(X, V) Γ(X, W) r = rs X h r)
    (l : SecOn M V →ₗ[Γ(X, V)] SecOn M W) (hl : ∀ s, l s = restrict M h s) :
    IsBaseChange Γ(X, W) l := by sorry
