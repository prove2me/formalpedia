-- Prove2me | Theorems.hex_42.hex_1d.Thm_GlobalTheory_ThK_Dbl_Herm_line_cpt
-- name    : GlobalTheory.ThK.Dbl.Herm.line_cpt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:19:38.474387+00:00
-- url     : https://prove2.me/theorems/421dcbec-eacc-5e02-8018-fdaa6a508b3f
-- title:
--   Herm: line cpt
-- statement:
--   The Herm construction uses the line cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/RankPolData.lean#L76-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/RankPolData.lean#L76-L102

import Definitions.hex_7a.hex_1e.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FinOrbit
import Definitions.hex_62.hex_38.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FdEqZero
import Definitions.hex_e7.hex_a4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_NonZero
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_d7.hex_13.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_IntegrableOnRight
import Definitions.hex_45.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CountableCompactOpen
import Definitions.hex_6f.hex_ba.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RankPolData
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix Cardinal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.ThK.Dbl.Herm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {B : Base F E} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {om : Rep σ X W}

theorem GlobalTheory.ThK.Dbl.Herm.line_cpt {J : Matrix (Fin n) (Fin n) E} (cW : Cpt σ J) {μ : Measure (UA σ J)} {D : Set (UA σ J)} (hμ : μ.IsHaarMeasure)
    (hD : IsFundamentalDomain (ratU σ J) D μ) {P : Type} [AddCommGroup P] [Module ℂ P] {u v v' : P →ₗ[ℂ] (UA σ J → ℂ)}
    (ρ : UA σ J →* Module.End ℂ P) (H : ∀ w ∈ ({u, v, v'} : Set _), (∀ x, Continuous (w x)) ∧
      (∀ x, ∀ γ ∈ ratU σ J, ∀ g, w x (γ * g) = w x g) ∧ (∀ g x h, w (ρ g x) h = w x (h * g)) ∧ ∀ x, u x = 0 → w x = 0)
    (hr : Module.rank ℂ (LinearMap.range u) ≤ ℵ₀) (K : Subgroup (UA σ J)) (k1 : IsOpen (K : Set (UA σ J)))
    (k2 : IsCompact (K : Set (UA σ J)))
    (irr : ∀ N : Submodule ℂ P, LinearMap.ker u ≤ N → (∀ g, ∀ x ∈ N, ρ g x ∈ N) → N ≤ LinearMap.ker u ∨ N = ⊤) :
    ∃ lam : ℂ, ∀ x y, pet μ D (v x) (v' y) = lam * pet μ D (u x) (u y) := by sorry
