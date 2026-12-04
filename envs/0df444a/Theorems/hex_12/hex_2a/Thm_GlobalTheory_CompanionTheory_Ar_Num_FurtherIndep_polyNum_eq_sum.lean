-- Prove2me | Theorems.hex_12.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_Num_FurtherIndep_polyNum_eq_sum
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FurtherIndep.polyNum_eq_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:11:57.775896+00:00
-- url     : https://prove2.me/theorems/122abdd6-2c8d-5c97-9476-b322a6078671
-- title:
--   Further Indep: poly Num eq sum
-- statement:
--   The Further Indep construction uses the poly Num eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FlagFurtherTermIndependentStatement.lean#L17-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FlagFurtherTermIndependentStatement.lean#L17-L40

import Mathlib
import Definitions.hex_5a.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisFurther
import Definitions.hex_66.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagFurtherTermIndep
import Definitions.hex_b9.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinVertDivFibreVariety
import Definitions.hex_4a.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagVertSymmIndep
import Definitions.hex_9b.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrict
import Definitions.hex_5b.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagFrameOfFullFlag
import Definitions.hex_d3.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsFieldIntersectionExample
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_ce.hex_19.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumIntNumLClassListEqOfIsSymmetricStatement
import Definitions.hex_17.hex_88.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FlagFurtherTermIndependentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FurtherIndep
open MvPolynomial GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR

theorem GlobalTheory.CompanionTheory.Ar.Num.FurtherIndep.polyNum_eq_sum {F : Type} [Field F] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
    [∀ k, Fintype (ι k)] (I : ReciprocityTheory.ChartRestriction.G.AI.I1.IFamily F ι)
    (hI : ReciprocityTheory.ChartRestriction.G.AI.I1.IsFieldIntersection I) (V : Ideal (MRing ι F)) (e : ℕ)
    (hV : ReciprocityTheory.ChartRestriction.G.AI.I1.IsProjVarF V e) {N : ℕ} (d : Fin N → K → ℤ)
    (G : MvPolynomial (Fin N) ℤ) (c n : ℕ) (Y : Fin n → K → ℤ) (hG : G.IsHomogeneous c)
    (hcn : c + n = e) :
    IndefiniteRowSideFullHecke.NumbersDVR.Bundles.polyNum I V e (Fin.append d Y)
                              (rename (Fin.castAdd n) G * ∏ j : Fin n, X (Fin.natAdd N j)) =
      ∑ μ ∈ G.support, G.coeff μ * intNumL F V (classList d μ ++ List.ofFn Y) := by sorry
