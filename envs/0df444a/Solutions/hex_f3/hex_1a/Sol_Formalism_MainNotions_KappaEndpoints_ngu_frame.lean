-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.ngu_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:47:03.015547+00:00
-- url     : https://prove2.me/submissions/fe7882e6-10f2-479d-8fef-bef776912c89

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_03.hex_2b.Thm_Formalism_MainNotions_KappaEndpoints_ngu_smulO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.MainNotions.S.LocNG
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S.Loc ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution {r : ℕ} (f : Fin (r + 1) → V) (g : V ≃ₗ[E] V) (row : Fin (r + 1) → Fin (r + 1) → E)
    (h1 : ∀ b i, b < i → row b i = 0) (h2 : ∀ b, row b b = 1) (h3 : ∀ b, g (f b) = ∑ i, row b i • f i)
    (c : E) (hcO : c ∈ M.L.O) (hc : ∀ b i, c * row b i ∈ M.L.O) (Λ : Submodule M.L.O V)
    (hΛ : ∀ i : Fin (r + 1), c ^ (i : ℕ) • f i ∈ Λ) (b : Fin (r + 1)) : g (c ^ (b : ℕ) • f b) ∈ Λ := by
  rw [map_smul, h3, Finset.smul_sum]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  rcases lt_trichotomy i b with hlt | rfl | hgt
  · have hlt' : (i : ℕ) < (b : ℕ) := hlt
    have e : c ^ (b : ℕ) • row b i • f i = (c ^ ((b : ℕ) - i - 1) * (c * row b i)) • (c ^ (i : ℕ) • f i) := by
      rw [smul_smul, smul_smul]
      congr 1
      have hb : (b : ℕ) = ((b : ℕ) - i - 1) + 1 + i := by omega
      conv_lhs => rw [hb, pow_add, pow_add, pow_one]
      ring
    rw [e]
    exact ngu_smulO Λ (M.L.O.mul_mem (M.L.O.pow_mem hcO _) (hc b i)) (hΛ i)
  · rw [h2, one_smul]; exact hΛ i
  · rw [h1 b i hgt, zero_smul, smul_zero]; exact Λ.zero_mem
end Formalism.MainNotions.KappaEndpoints
