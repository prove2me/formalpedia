-- Prove2me | Theorems.hex_39.hex_8d.Thm_GlobalTheory_AbLaw_SecOn_isLocalizedModule_of_ringHom
-- name    : GlobalTheory.AbLaw.SecOn.isLocalizedModule_of_ringHom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:43:41.792673+00:00
-- url     : https://prove2.me/theorems/398dc2ef-5ea3-5dbe-8806-4a6ddb32d827
-- title:
--   Sec On: is Localized Module of ring Hom
-- statement:
--   The Sec On construction uses the is Localized Module of ring Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/IsLocalizedModuleResBasicOpenOfQcqs.lean#L53-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/IsLocalizedModuleResBasicOpenOfQcqs.lean#L53-L61

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulEqMapOfIsCompactOfIsQuasiSeparated
import Definitions.hex_5f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_BijectiveToPushforwardComp
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Theorems.hex_8f.hex_02.Thm_GlobalTheory_QCoh_isLocalizedModule_of_ringHom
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

theorem GlobalTheory.AbLaw.SecOn.isLocalizedModule_of_ringHom (hM : M.IsLB) (hV : IsCompact (V : Set X))
    (hV' : IsQuasiSeparated (V : Set X)) {A : Type*} [CommRing A] (φ : A →+* Γ(X, V)) (a : A)
    (h : W ≤ V) (hW : W = X.basicOpen (φ a)) [Module A (SecOn M V)] [Module A (SecOn M W)]
    (hsV : ∀ (r : A) (s : SecOn M V), r • s = φ r • s)
    (hsW : ∀ (r : A) (s : SecOn M W), r • s = rs X h (φ r) • s)
    (l : SecOn M V →ₗ[A] SecOn M W) (hl : ∀ s, l s = restrict M h s) :
    IsLocalizedModule.Away a l := by sorry
