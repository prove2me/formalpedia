-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.MQ.sat_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:31:15.477525+00:00
-- url     : https://prove2.me/submissions/ec77bbdf-cad4-4e77-bf02-7119371bd76a

import Definitions.hex_3d.hex_92.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpansionFormAll
import Definitions.hex_1e.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelQPfA
import Theorems.hex_7a.hex_94.Thm_Formalism_MainNotions_N_Ln34_MQ_smulLA_eq
import Theorems.hex_8e.hex_47.Thm_Formalism_MainNotions_N_Ln34_MQ_range_iff
import Theorems.hex_05.hex_ce.Thm_Formalism_MainNotions_N_Ln34_MQ_coord_smulE
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.MQ
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
variable {W T}
namespace Formalism.MainNotions.N.Ln34.MQ
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (π' : LetA O n) (c : ZMod n) (bL : Basis ι O (LcQ W T π' c))
    (hlet : ∀ a : O, a ≠ 0 → ∀ u : W.EE,
      (∃ g ∈ W.AΔ, algebraMap (LetA O n) W.EE π' * u = algebraMap (LetA O n) W.EE ((letE c : LetA O n) * g)) →
      (∃ g ∈ W.AΔ, a • u = algebraMap (LetA O n) W.EE ((letE c : LetA O n) * g)) →
      ∃ g ∈ W.AΔ, u = algebraMap (LetA O n) W.EE ((letE c : LetA O n) * g)) :
    ∀ a : O, a ≠ 0 → ∀ z : LA W T π' c, smulLA W T π' c π' z ∈ LinearMap.range (toLA W T π' c ⊤) →
      a • z ∈ LinearMap.range (toLA W T π' c ⊤) → z ∈ LinearMap.range (toLA W T π' c ⊤) := by
  intro a ha z h1 h2
  rw [range_iff π' c bL] at h1 h2 ⊢
  intro i
  refine hlet a ha _ ?_ ?_
  · obtain ⟨g, hg, e⟩ := h1 i
    exact ⟨g, hg, by rw [← e, smulLA_eq, coord_smulE]⟩
  · obtain ⟨g, hg, e⟩ := h2 i
    exact ⟨g, hg, by rw [← e, map_smul, Finsupp.smul_apply]⟩
end Formalism.MainNotions.N.Ln34.MQ
