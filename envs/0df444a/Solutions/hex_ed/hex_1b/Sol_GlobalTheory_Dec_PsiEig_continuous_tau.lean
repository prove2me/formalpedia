-- Prove2me | solution 1 for GlobalTheory.Dec.PsiEig.continuous_tau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:37:47.872947+00:00
-- url     : https://prove2.me/submissions/e38d4fd2-16dd-47c6-89d7-a0395bb1b850

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_bd.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiCentreEigenfunctionDiscreteSeriesStatement
import Definitions.hex_38.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiRestrictionHolomorphicNearOneStatement
import Definitions.hex_55.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalyticStatement
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesCentreEigenfunctionsDiscreteSeries
import Theorems.hex_ac.hex_d3.Thm_GlobalTheory_Dec_PsiEig_continuous_toMK
import Theorems.hex_33.hex_fa.Thm_Formalism_REAL_mem_KG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.PsiEig
variable {n : ℕ}
local notation "Mt" => Matrix (Fin n) (Fin n) ℂ
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.Dec.PsiEig
theorem _root_.solution {ε : Fin n → Bool} {abelian₂ : Fin n → ℝ} {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] {τ : Mt → (W →L[ℂ] W)} {w : W} (h : IsTau ε abelian₂ τ w) (v : W) :
    Continuous (fun k : KG ε => τ (toMK k) v) := by
  obtain ⟨hfd, -, hdiff, -⟩ := h
  have := hfd
  let b := stdOrthonormalBasis ℂ W
  have hK : ∀ k : KG ε, toMK k ∈ KC ε := fun k =>
    ⟨Units.isUnit _, ((Formalism.REAL.mem_KG ε _).1 k.2).2⟩
  have hc : ∀ i, Continuous (fun k : KG ε => ⟪b i, τ (toMK k) v⟫_ℂ) := fun i =>
    (hdiff (b i) v).continuousOn.comp_continuous (continuous_toMK ε) fun k => hK k
  have e : (fun k : KG ε => τ (toMK k) v) = fun k => ∑ i, ⟪b i, τ (toMK k) v⟫_ℂ • b i := by
    funext k; exact (b.sum_repr' _).symm
  rw [e]
  exact continuous_finsetSum _ fun i _ => (hc i).smul continuous_const
end GlobalTheory.Dec.PsiEig
