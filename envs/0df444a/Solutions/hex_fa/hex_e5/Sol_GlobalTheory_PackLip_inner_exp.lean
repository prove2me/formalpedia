-- Prove2me | solution 1 for GlobalTheory.PackLip.inner_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:03:00.68642+00:00
-- url     : https://prove2.me/submissions/b398d48b-540f-48cb-a512-c94b7b7ddc31

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_16.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_Adapted
import Definitions.hex_67.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelOfDualParameter
import Definitions.hex_c2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbLEqEmbOptL
import Definitions.hex_99.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryStabiliserEmbeddingNormLaws
import Definitions.hex_31.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DKerHasCompactSupport
import Definitions.hex_9e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothVectorMatrixCoeffIntegrable
import Theorems.hex_52.hex_3d.Thm_P2M_GlobalTheory_PackLip_exp_mem__a97402fea2ff
import Theorems.hex_f6.hex_54.Thm_P2M_GlobalTheory_PackLip_rep_mul__15e0aa35383d
import Theorems.hex_75.hex_80.Thm_P2M_GlobalTheory_PackLip_exp_add__4da6dcd64ce2
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PackLip
open Formalism.MainNotions.S GlobalTheory.Ell
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.PackLip
theorem _root_.solution (hπ : IsURepOn (UJset ε) π) {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Y ∈ lieOf (Formalism.REAL.Jm ε)) (t : ℝ)
    (u w : H) : ⟪u, π (NormedSpace.exp (t • Y)) w⟫_ℂ = ⟪π (NormedSpace.exp ((-t) • Y)) u, w⟫_ℂ := by
  obtain ⟨⟨hone, -⟩, hiso, -⟩ := id hπ
  have hm1 : NormedSpace.exp ((-t) • Y) * NormedSpace.exp (t • Y) = 1 := by
    rw [← exp_add', neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  have hw : π (NormedSpace.exp ((-t) • Y)) (π (NormedSpace.exp (t • Y)) w) = w := by
    rw [← rep_mul' hπ (exp_mem' hY (-t)) (exp_mem' hY t), hm1, hone]
    rfl
  let T : H →ₗᵢ[ℂ] H :=
    { toLinearMap := (π (NormedSpace.exp ((-t) • Y)) : H →ₗ[ℂ] H)
      norm_map' := hiso _ (exp_mem' hY (-t)) }
  have key := T.inner_map_map u (π (NormedSpace.exp (t • Y)) w)
  change ⟪π (NormedSpace.exp ((-t) • Y)) u, π (NormedSpace.exp ((-t) • Y)) (π (NormedSpace.exp (t • Y)) w)⟫_ℂ
    = _ at key
  rw [hw] at key
  exact key.symm
end GlobalTheory.PackLip
