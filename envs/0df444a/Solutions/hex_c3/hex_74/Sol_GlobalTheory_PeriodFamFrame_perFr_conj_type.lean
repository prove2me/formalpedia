-- Prove2me | solution 1 for GlobalTheory.PeriodFamFrame.perFr_conj_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:35:25.450246+00:00
-- url     : https://prove2.me/submissions/9e78772a-d14f-4c8e-a655-b8bc620c7f58

import Mathlib
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_7f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricUniformisationSmoothOnInterior
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtEqOfPtOfFrameEq
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_ad.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LminorSubmatrixCastSucc
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_70.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnitHmD
import Definitions.hex_4b.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAnalyticFrameFamilyOfHolomorphicPeriodMaps
import Theorems.hex_93.hex_a6.Thm_GlobalTheory_PeriodFamFrame_sum_fin_ite
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_03.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_UH_conjEmb_conjEmb
import Theorems.hex_5f.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_UH_conjEmb_not_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open GlobalTheory.PointChern Filter Topology
open scoped Matrix
open GlobalTheory GlobalTheory.PeriodFamFrame
open ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.PeriodFamFrame
theorem _root_.solution (X : Data E r) (x : Frame X.Ψ r) (ρ : X.Ψ) (w : Fin r → E) (i : ℕ) :
    Formalism.L2.PjFree.perFr X x w (conjEmb ρ.1) i =
      ∑ k : Fin r, (if (k : ℕ) = X.p0 - 1 - i then hermC ρ.1 X.Gm (col (mat x ρ) k) (Data.emb ρ.1 w) else 0) := by
  rw [sum_fin_ite]
  unfold Formalism.L2.PjFree.perFr
  rw [dif_neg (ReciprocityTheory.ChartRestriction.G.PullbackSections.UH.conjEmb_not_mem X ρ)]
  have h' : conjEmb (conjEmb ρ.1) ∈ X.Ψ := by rw [ReciprocityTheory.ChartRestriction.G.PullbackSections.UH.conjEmb_conjEmb]; exact ρ.2
  rw [dif_pos h']
  suffices ∀ τ' (h' : τ' ∈ X.Ψ), τ' = ρ.1 →
      (if hj : X.p0 - 1 - i < r then hermC τ' X.Gm (col (mat x ⟨τ', h'⟩) ⟨X.p0 - 1 - i, hj⟩) (Data.emb τ' w) else 0) =
      (if hj : X.p0 - 1 - i < r then hermC ρ.1 X.Gm (col (mat x ρ) ⟨X.p0 - 1 - i, hj⟩) (Data.emb ρ.1 w) else 0) from
    this _ h' (ReciprocityTheory.ChartRestriction.G.PullbackSections.UH.conjEmb_conjEmb _)
  rintro τ' h' rfl
  rfl
end GlobalTheory.PeriodFamFrame
