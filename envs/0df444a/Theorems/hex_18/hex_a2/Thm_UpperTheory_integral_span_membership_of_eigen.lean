-- Prove2me | Theorems.hex_18.hex_a2.Thm_UpperTheory_integral_span_membership_of_eigen
-- name    : UpperTheory.integral_span_membership_of_eigen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:30:31.698624+00:00
-- url     : https://prove2.me/theorems/18a21324-684b-515a-8c2f-f42717e0932d
-- title:
--   Upper Theory: integral span membership of eigen
-- statement:
--   The Upper Theory construction uses the integral span membership of eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/IntegralSpanMembershipOfEigen.lean#L139-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/IntegralSpanMembershipOfEigen.lean#L139-L169

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_26.hex_e3.Def_Development_AutomorphicArithmetic_CyclotomicBounds_TraceDuality_Casimir
import Definitions.hex_8a.hex_3a.Def_Development_AutomorphicArithmetic_CyclotomicBounds_TraceDuality_LocalGen
import Definitions.hex_4c.hex_97.Def_Development_AutomorphicArithmetic_CyclotomicBounds_TraceDuality_NormGen
import Definitions.hex_95.hex_60.Def_Development_AutomorphicArithmetic_DivisorFrames_IntegralSpanMembershipOfEigen
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_c8.hex_04.Thm_GlobalTheory_HilbertSamuel_Data_IntegralBound_baseChange
import Theorems.hex_7f.hex_bd.Thm_GlobalTheory_HilbertSamuel_Geo_Positivity_baseChange
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.RootFrame

theorem UpperTheory.integral_span_membership_of_eigen :
    ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (p : ℕ) [Fact p.Prime] (σ : 𝓞 E →+* ℂ_[p]), ∃ δ : ℂ_[p], δ ≠ 0 ∧ Real.log ‖δ‖ = -(vDiff E p * Real.log p) ∧ ∀ (La : Type) [AddCommGroup La] [Module (𝓞 E) La] [Module.Finite (𝓞 E) La] [Module.IsTorsionFree ℤ La] (y : ℂ_[p] ⊗[ℤ] La), (∀ o : 𝓞 E, ((LinearMap.lsmul (𝓞 E) La o).restrictScalars ℤ).baseChange ℂ_[p] y = σ o • y) → (δ • y ∈ Submodule.span ↥(intO ℂ_[p]) (Set.range fun a : La => (1 : ℂ_[p]) ⊗ₜ[ℤ] a) ↔ ∃ z ∈ Submodule.span ↥(intO ℂ_[p]) (Set.range fun a : La => (1 : ℂ_[p]) ⊗ₜ[ℤ] a), y - z ∈ Submodule.span ℂ_[p] {u : ℂ_[p] ⊗[ℤ] La | ∃ (o : 𝓞 E) (u' : ℂ_[p] ⊗[ℤ] La), u = ((LinearMap.lsmul (𝓞 E) La o).restrictScalars ℤ).baseChange ℂ_[p] u' - σ o • u'}) := by sorry
