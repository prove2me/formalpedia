-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Pos2.deriv_prod_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:00:16.714435+00:00
-- url     : https://prove2.me/submissions/24d4ebc2-aea6-42ce-9ca4-f091590f1ab7

import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_39.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeibnizOrderOfExactSequences
import Definitions.hex_fc.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNontrivialDerivative
import Definitions.hex_73.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetIteratedPhiEquivStatement
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_85.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentQuotientOfTwoSegment
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_f9.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_SubquotientBounds_LeOfSubsingletonSubQuot
import Theorems.hex_9d.hex_3d.Thm_PositivityTheory_RgUd_Prod_Pos2_le_of_subsingleton_subQuot
import Theorems.hex_f2.hex_df.Thm_PositivityTheory_RgUd_Prod_Pos2_subsingleton_of_filt
import Theorems.hex_46.hex_d9.Thm_PositivityTheory_RgUd_Prod_Pos2_piece_sub
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_e1.hex_db.Thm_GroundTheory_Automorphic_IsSubquotient_subsingleton
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Pos2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (ψ : AddChar k Circle)
namespace PositivityTheory.RgUd.Prod.Pos2
theorem _root_.solution (hc : Continuous ψ) (h1 : ψ ≠ 1) (hL : GlobalTheory.RgGu.Leib.LeibnizOrd k) {r t : ℕ}
    (π₁ : GRep k r) (π₂ : GRep k t) (s₁ : IsSmooth π₁.ρ) (s₂ : IsSmooth π₂.ρ) {h₁ h₂ : ℕ} (T₁ : IsTop ψ π₁ h₁)
    (T₂ : IsTop ψ π₂ h₂) (ℓ n : ℕ) (e : r + t = n + ℓ) (hl : h₁ + h₂ < ℓ) :
    Subsingleton (derivB ψ ℓ ((π₁.prod π₂).cast e)).V := by
  obtain ⟨F, hF, h0, hl', hpc⟩ := hL ψ hc h1 r t ℓ n e π₁ π₂ s₁ s₂
  refine subsingleton_of_filt h0 hl' fun i hi => ?_
  have hp := hpc i hi
  by_cases hcond : i ≤ r ∧ ℓ - i ≤ t
  · rw [dif_pos hcond] at hp
    obtain ⟨hsz, ⟨E⟩⟩ := hp
    have := piece_sub ψ π₁ π₂ T₁ T₂ ℓ i n hcond hsz (by omega)
    have := E.toLinearEquiv.toEquiv.subsingleton
    exact le_antisymm le_of_subsingleton_subQuot (hF (Nat.le_succ i))
  · rw [dif_neg hcond] at hp
    exact hp
end PositivityTheory.RgUd.Prod.Pos2
