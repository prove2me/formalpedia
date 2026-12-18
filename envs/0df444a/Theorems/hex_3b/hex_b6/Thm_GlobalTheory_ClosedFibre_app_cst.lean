-- Prove2me | Theorems.hex_3b.hex_b6.Thm_GlobalTheory_ClosedFibre_app_cst
-- name    : GlobalTheory.ClosedFibre.app_cst
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T00:36:35.381429+00:00
-- url     : https://prove2.me/theorems/3bb602da-6ff1-5269-9fa7-b4afc6a294c7
-- title:
--   Closed Fibre: app cst
-- statement:
--   The Closed Fibre construction uses the app cst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatioGenerationModMaxIdealOfClosedFibre.lean#L69-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatioGenerationModMaxIdealOfClosedFibre.lean#L69-L80

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_de.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecRatioEqRefl
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_0a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GermRatioAgreeSelf
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_53.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionAppLESurjectiveAndKer
import Definitions.hex_e3.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatioGenerationModMaxIdealOfClosedFibre
import Theorems.hex_1b.hex_d3.Thm_GlobalTheory_AbLaw_Seesaw_app_cst
import Theorems.hex_25.hex_bf.Thm_GlobalTheory_PrimSec_app_cst
import Theorems.hex_3d.hex_ad.Thm_GlobalTheory_SmallExtLift_app_cst
import Theorems.hex_8a.hex_fe.Thm_GlobalTheory_ValGenExtend_app_cst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ClosedFibre
variable (R : Type) [CommRing R] (I : Ideal R)

theorem GlobalTheory.ClosedFibre.app_cst (e : ℕ) (G : Over (Spec (CommRingCat.of R)))
    (V : (thickObj R I e G).left.Opens) (a : R) :
    (Scheme.Hom.app (incl R I e G) V).hom (GlobalTheory.AbLaw.cst ((fstG I e G).left ≫ G.hom) V a) =
      GlobalTheory.AbLaw.cst ((fstG I 0 G).left ≫ G.hom) (incl R I e G ⁻¹ᵁ V) a := by sorry
