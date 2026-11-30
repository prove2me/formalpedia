-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Ln34_framepf____a3e5e1d8d4e2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:13:01.596101+00:00
-- url     : https://prove2.me/submissions/e27da25f-9aa7-4cb9-86d9-2f87963158a9

import Definitions.hex_92.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfNat
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_23.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfEqv
import Theorems.hex_bf.hex_51.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf___cancel_c2c1cbe5580e
import Theorems.hex_7b.hex_c4.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf__A___f5e644c51458
import Theorems.hex_b6.hex_78.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf___unit_200cb78d54d5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n}
variable {e s' : ℕ} {π' : LetA O n} {E : ZMod n → Polynomial O}
    (hR : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W e s' π' E)
include hR
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution : ∃ f ∈ W.AΔ, W.γA W.gam π' = π' * f := by
  obtain ⟨w, hw⟩ := hR.2.2.2.2.2.2.1
  have he : W.γA W.gam π' = π' * (1 + w * Formalism.MainNotions.DeltaInvariantLattices.Eat E π') := by
    linear_combination hw
  exact ⟨_, framepf_Δ_cancel (framepf_γA_Δ _ hR.1) hR.1 (framepf_π_unit hR) he, he⟩
end Formalism.MainNotions.N.Ln34
