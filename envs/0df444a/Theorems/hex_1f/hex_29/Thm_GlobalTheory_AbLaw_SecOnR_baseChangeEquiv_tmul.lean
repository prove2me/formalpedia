-- Prove2me | Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
-- name    : GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T06:49:59.766344+00:00
-- url     : https://prove2.me/theorems/1f299c25-f42c-50cd-ae24-e1e55bc9e148
-- title:
--   Sec On R: base Change Equiv tmul
-- statement:
--   The Sec On R construction uses the base Change Equiv tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/IsLocalizedModuleResBasicOpenOfQcqs.lean#L268-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/IsLocalizedModuleResBasicOpenOfQcqs.lean#L268-L271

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
open GlobalTheory.AbLaw.SecOnR
variable (f : X ⟶ Spec (CommRingCat.of R)) {M : LB X} {V W : X.Opens}
variable {f} [Algebra R R'] {f' : X' ⟶ Spec (CommRingCat.of R')} {π : X' ⟶ X}

theorem GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul (hM : M.IsLB)
    (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (hV : IsAffineOpen V)
    {V' : X'.Opens} (e : V' = π ⁻¹ᵁ V) (c : R') (s : SecOnR f M V) :
    baseChangeEquiv hM H hV e (c ⊗ₜ s) = c • pull M H.w V V' e.le s := by sorry

attribute [defeq] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
