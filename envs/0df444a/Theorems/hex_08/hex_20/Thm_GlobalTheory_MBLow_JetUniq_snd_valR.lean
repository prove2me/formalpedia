-- Prove2me | Theorems.hex_08.hex_20.Thm_GlobalTheory_MBLow_JetUniq_snd_valR
-- name    : GlobalTheory.MBLow.JetUniq.snd_valR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T05:22:44.654887+00:00
-- url     : https://prove2.me/theorems/0820e88a-12a1-5cf6-bb6b-9510c3f63df0
-- title:
--   Jet Uniq: snd val R
-- statement:
--   The Jet Uniq construction uses the snd val R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantsJetsChangeSectionBasis.lean#L133-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantsJetsChangeSectionBasis.lean#L133-L137

import Mathlib
import Definitions.hex_95.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KeyPBIff
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_26.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeyRuleScaleSectionPowEight
import Definitions.hex_87.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CombSnd
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_16.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsJetsChangeSectionBasis
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.JetUniq
open GlobalTheory.MBLow.ScaleJet
variable {R : Type} [CommRing R] {A : Over (Sp R)} [GrpObj A]

theorem GlobalTheory.MBLow.JetUniq.snd_valR [IsCommMonObj A] {n : ℕ} {v : Fin n → (epsR R ⟶ A)} (hv : ∀ k, IsTangent (v k)) {c : Fin n → R}
    {w : epsR R ⟶ A} (hc : IsLieComb c v w) {V : A.left.Opens} (hV : ⊤ ≤ eSec A ⁻¹ᵁ V) (f : Γ(A.left, V)) :
    (valR (A := DualNumber R) w.left V f).snd = ∑ k, c k * (valR (A := DualNumber R) (v k).left V f).snd := by sorry
