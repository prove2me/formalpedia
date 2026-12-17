-- Prove2me | Theorems.hex_16.hex_bf.Thm_GlobalTheory_KSSymm_nsmul_eq_zero_of_radical
-- name    : GlobalTheory.KSSymm.nsmul_eq_zero_of_radical
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:59:39.30227+00:00
-- url     : https://prove2.me/theorems/16bfe362-e7a0-5084-bd2e-7639abf8662f
-- title:
--   KSSymm: nsmul eq zero of radical
-- statement:
--   The KSSymm construction uses the nsmul eq zero of radical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NsmulEqZeroOfRadical.lean#L71-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NsmulEqZeroOfRadical.lean#L71-L99

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveLiftIff
import Definitions.hex_d3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FracIdExistsTotPos
import Definitions.hex_29.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSurjectiveGeomFibre
import Definitions.hex_99.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetRingMorphismUniqueness
import Definitions.hex_f7.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfCoprime
import Definitions.hex_9a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NsmulEqZeroOfRadical
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TensorProduct NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.AbDual GlobalTheory.AbLaw
  GlobalTheory.CechPic GlobalTheory.Published
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.KSSymm
variable {F : Type} [Field F] [NumberField F] {𝔠 : FracId F} {R : Type} [CommRing R] (X : Obj F 𝔠 (Sp R))
variable {X}

theorem GlobalTheory.KSSymm.nsmul_eq_zero_of_radical [IsTotallyReal F] (HR : AbelianDeRham) (HD : DualAbelianScheme) {c : 𝔠.elt} {m : ℕ}
    (hm0 : 0 < m) (hm : ∀ d : 𝔠.elt, ∃ t : 𝓞 F, (m : 𝓞 F) • d = t • c) {ψ : HdR X.A →ₗ[R] HdR X.A →ₗ[R] R}
    (hψ : IsCorrForm (dp0 R) (𝟙 _) X.A X.A (X.P c) ψ) {y : HdR X.A} (hy : ∀ x, ψ x y = 0) : m • y = 0 := by sorry
