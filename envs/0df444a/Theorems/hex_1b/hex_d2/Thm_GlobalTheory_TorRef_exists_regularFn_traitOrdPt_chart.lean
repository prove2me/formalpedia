-- Prove2me | Theorems.hex_1b.hex_d2.Thm_GlobalTheory_TorRef_exists_regularFn_traitOrdPt_chart
-- name    : GlobalTheory.TorRef.exists_regularFn_traitOrdPt_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:29:03.280485+00:00
-- url     : https://prove2.me/theorems/1bd21412-7444-54ee-8939-17b7ca5cf12e
-- title:
--   Tor Ref: exists regular Fn trait Ord Pt chart
-- statement:
--   The Tor Ref construction uses the exists regular Fn trait Ord Pt chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLocalRegularFnOrdinary.lean#L44-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLocalRegularFnOrdinary.lean#L44-L94

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_84.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeLinearFormPositivityStatement
import Definitions.hex_82.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFormsRegularInConeStatement
import Definitions.hex_a5.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalConeExistenceAtPointStatement
import Definitions.hex_a9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DimZeroStalkTrivialPeriodStatement
import Definitions.hex_ae.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRegularGermRepresentativeStatement
import Definitions.hex_b2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalRegularFnOrdinary
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
open GlobalTheory GlobalTheory.TorRef

theorem GlobalTheory.TorRef.exists_regularFn_traitOrdPt_chart : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} (Z : GMod Xo c) (Cn : ∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] (m : ℕ), (Fin m → LinearMap.BilinForm ℤ X) → Prop) (φ : InvFun (𝓞 E)), HasCones Cn Z → HasLinForms Cn φ → ∀ z : Z.X, ∃ (U : Z.X.Opens) (_ : z ∈ U) (f : Γ(Z.X, U)), IsRegularFn f ∧ TraitOrdPt φ Z U f z ∧ ∀ q ∈ U, q ⤳ z → ringKrullDim (Z.X.presheaf.stalk q) ≤ 1 → TraitOrdPt φ Z U f q := by sorry
