-- Prove2me | Theorems.hex_32.hex_5f.Thm_GlobalTheory_GroupBplus_Aff_exists_tors_mulEquiv_of_isGrpPullback
-- name    : GlobalTheory.GroupBplus.Aff.exists_tors_mulEquiv_of_isGrpPullback
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:15:38.202851+00:00
-- url     : https://prove2.me/theorems/325f91cb-a3e0-5718-a4c0-d380fb4f0801
-- title:
--   Aff: exists tors mul Equiv of is Grp Pullback
-- statement:
--   The Aff construction uses the exists tors mul Equiv of is Grp Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionIsoOfGroupPullbackGeneric.lean#L37-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionIsoOfGroupPullbackGeneric.lean#L37-L47

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_1d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionIsoOfGroupPullbackGeneric
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF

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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff

theorem GlobalTheory.GroupBplus.Aff.exists_tors_mulEquiv_of_isGrpPullback (R K : Type) [CommRing R] [Field K] [Algebra R K] (G : Over (Sp R))
    [GrpObj G] [IsCommMonObj G] (G₀ : Over (Sp K)) [GrpObj G₀] [IsCommMonObj G₀] (F : G₀.left ⟶ G.left)
    (hF : IsGrpPullback G₀ G (spMap (algebraMap R K)) F) (N : ℕ) (B : Type) [CommRing B] [Algebra R B] [Algebra K B]
    [IsScalarTower R K B] : ∃ τ : Tors G₀ N B ≃* Tors G N B, ∀ z', (τ z').1.left = z'.1.left ≫ F := by sorry
