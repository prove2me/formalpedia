-- Prove2me | Theorems.hex_1f.hex_64.Thm_GlobalTheory_UPel_HT_PTors_exists_lev_of_card
-- name    : GlobalTheory.UPel.HT.PTors.exists_lev_of_card
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T03:36:31.612018+00:00
-- url     : https://prove2.me/theorems/1f642fac-8d6d-5a90-8eab-2f931d213418
-- title:
--   PTors: exists lev of card
-- statement:
--   The PTors construction uses the exists lev of card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFirstFromResolutionAndGaga.lean#L262-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFirstFromResolutionAndGaga.lean#L262-L323

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMoritaLatticeQuotientTorsion
import Definitions.hex_0a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatLocalResidueTensorInjective
import Definitions.hex_84.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionBySetPowOfDivisibleNumberField
import Definitions.hex_e6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionBySetPowFreeOfCardPowNumberField
import Definitions.hex_d9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIsAlgClosed
import Definitions.hex_a4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumsVanishAtPlaces
import Definitions.hex_82.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyEndCharpolySpec
import Definitions.hex_4e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyDegreeEqCardKernelOfKilledByInvertible
import Definitions.hex_7c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRelativeDimensionAbelianVarietyField
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_08.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFirstFromResolutionAndGaga
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_8b.hex_d4.Thm_GlobalTheory_DualCon_Fam_ev
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.PTors
variable {p : ℕ} [Fact p.Prime] (D : Datum p)

theorem GlobalTheory.UPel.HT.PTors.exists_lev_of_card (G : Type) [CommGroup G] (act : D.O → G → G)
    (hmul : ∀ b g h, act b (g * h) = act b g * act b h) (hone : ∀ g, act 1 g = g)
    (hcomp : ∀ b c g, act (b * c) g = act b (act c g)) (hadd : ∀ b c g, act (b + c) g = act b g * act c g)
    (hdiv : ∀ n : ℕ, 0 < n → ∀ g : G, ∃ g' : G, g' ^ n = g)
    (hcount : letI := D.freeLa
      letI := D.finLa
      ∀ c : 𝓞 D.F, c ≠ 0 → LinearMap.det (mulLa D c) ≠ 0 →
        Nat.card {g : G // act (algebraMap (𝓞 D.F) D.O c) g = 1} = (LinearMap.det (mulLa D c)).natAbs) (e : ℕ) :
    ∃ ev : D.La → G, (∀ y z, ev (y + z) = ev y * ev z) ∧ (∀ (c : D.O) y, ev (c • y) = act c (ev y)) ∧
      (∀ y, ev y = 1 ↔ ∃ z, y = p ^ e • z) ∧ (∀ q : G, q ^ (p ^ e) = 1 ↔ ∃ y, ev y = q) := by sorry
