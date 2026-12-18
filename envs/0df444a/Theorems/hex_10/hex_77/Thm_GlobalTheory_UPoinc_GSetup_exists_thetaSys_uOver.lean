-- Prove2me | Theorems.hex_10.hex_77.Thm_GlobalTheory_UPoinc_GSetup_exists_thetaSys_uOver
-- name    : GlobalTheory.UPoinc.GSetup.exists_thetaSys_uOver
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:31:41.652884+00:00
-- url     : https://prove2.me/theorems/1077191b-bfec-5666-9bf7-8c580aaf2cca
-- title:
--   GSetup: exists theta Sys u Over
-- statement:
--   The GSetup construction uses the exists theta Sys u Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaSysUOver.lean#L158-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaSysUOver.lean#L158-L219

import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_37.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalModelNormalisationDedekind
import Definitions.hex_18.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticLevelAfterFiniteExtensionBase
import Definitions.hex_a6.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSystemSpreadOfLevelFractionField
import Definitions.hex_b9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymplecticLevelBaseChangePolarisedAbelian
import Definitions.hex_05.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSysUOver
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
noncomputable section
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.GSetup
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}

theorem GlobalTheory.UPoinc.GSetup.exists_thetaSys_uOver (Xo : Moduli D l) (c : Coeff l) {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
    [hb : ArithBase o Ω] (R₀ : Subalgebra o Ω) (hR₀ : R₀.FG) (hfr : ∀ z : Ω, ∃ a ∈ R₀, ∃ b ∈ R₀, z = a / b)
    (u₀ : Sp (ratHull R₀) ⟶ Xo.XF c) (A₁ : PolAV (Sp Ω))
    (hU : UOver Xo c A₁ (RingHom.id Ω) (spMap (ratHull R₀).val.toRingHom ≫ u₀)) (hS : HypS A₁.A A₁.L)
    (n k j : ℕ) (hn : n.Prime) (ho : Odd n) (hk : 2 ≤ k) (hj : 1 ≤ j) (hun : IsUnit (n : o)) (ze : oˣ)
    (lev : Out.Level A₁ ((n ^ j * (n ^ k) ^ 2) ^ 2) (unitOn (Units.map (algebraMap o Ω).toMonoidHom ze))) :
    ∃ (S : ThetaSys o Ω) (ρ : S.Real) (u : Sp (ratHull S.R) ⟶ Xo.XF c), S.N = (n ^ k) ^ 2 ∧ S.r = n ^ j ∧
      S.g = A₁.g ∧ UOver Xo c ρ.P (toRat S.R) u ∧
      spMap (ratHull S.R).val.toRingHom ≫ u = spMap (ratHull R₀).val.toRingHom ≫ u₀ := by sorry
