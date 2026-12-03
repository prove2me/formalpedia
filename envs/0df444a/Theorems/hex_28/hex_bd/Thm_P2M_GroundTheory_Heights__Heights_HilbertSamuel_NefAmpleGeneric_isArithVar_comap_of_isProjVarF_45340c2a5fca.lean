-- Prove2me | Theorems.hex_28.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleGeneric_isArithVar_comap_of_isProjVarF_45340c2a5fca
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleGeneric_isArithVar_comap_of_isProjVarF_45340c2a5fca
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T23:10:39.730393+00:00
-- url     : https://prove2.me/theorems/28bd9f52-7ec7-5d1c-ad38-59091f12bf2d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Ample Generic is Arith Var comap of is Proj Var F 45340c2a5fca: P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Ample Generic is Arith Var
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Ample Generic is Arith Var comap of is Proj Var F 45340c2a5fca construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Ample Generic is Arith Var comap of is Proj Var F 45340c2a5fca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNefAmpleGeneric.lean#L23-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNefAmpleGeneric.lean#L23-L64

import Mathlib
import Definitions.hex_9d.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefAmpleGeneric
import Definitions.hex_7f.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefOnGenericOfSemipos
import Definitions.hex_69.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsLinearIndependentOfGenerates
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
import Definitions.hex_0a.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyBridgeFull
import Definitions.hex_08.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericFibProps
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_d6.hex_f6.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRat
import Definitions.hex_f9.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AmpleSt
import Definitions.hex_27.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefAmpleGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.NefAmpleGeneric
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleGeneric_isArithVar_comap_of_isProjVarF_45340c2a5fca {K : Type} [Fintype K] [Nonempty K] {ι : K → Type}
    [∀ k, Fintype (ι k)] {W : Ideal (MRingOver ℚ ι)} {d : ℕ} (hW : IsProjVarF W d) :
    IsArithVar (W.comap (MvPolynomial.map (Int.castRingHom ℚ))) (d + 1) ∧
      (W.comap (MvPolynomial.map (Int.castRingHom ℚ))).map (MvPolynomial.map (Int.castRingHom ℚ)) = W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NefAmpleGeneric».«isArithVar_comap_of_isProjVarF» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleGeneric_isArithVar_comap_of_isProjVarF_45340c2a5fca
